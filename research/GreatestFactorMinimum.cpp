// Exact A354516 minimum search: smooth numbers plus four-prime enumeration.
// C++17, standard library, with an optional MSVC bit-scan intrinsic.
// Formulation: Jianing Song (OEIS), @dogaozden (project R1).
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef _MSC_VER
#include <intrin.h>
#endif

using U = std::uint64_t;
static std::vector<unsigned> primes;
static U X, best;
static unsigned target = 5, pindex;
static U p, smooth_limit, min_product;
static U leaves, large_m, factor_candidates, hit_checks;

static void require(bool b, const char* message) {
    if (!b) throw std::runtime_error(message);
}
static bool power_le(U a, unsigned n, U limit) {
    U value = 1;
    for (unsigned j = 0; j < n; ++j) {
        if (value > limit / a) return false;
        value *= a;
    }
    return true;
}
static U isqrt(U n) {
    U r = static_cast<U>(std::sqrt(static_cast<long double>(n)));
    while (r + 1 <= n / (r + 1)) ++r;
    while (r && r > n / r) --r;
    return r;
}
static void sieve(U limit) {
    require(limit < 100000000, "Sieve exceeds the documented memory cap.");
    std::vector<bool> composite(static_cast<std::size_t>(limit + 1), false);
    for (U q = 2; q <= limit; ++q) {
        if (composite[static_cast<std::size_t>(q)]) continue;
        primes.push_back(static_cast<unsigned>(q));
        if (q <= limit / q)
            for (U m = q * q; m <= limit; m += q)
                composite[static_cast<std::size_t>(m)] = true;
    }
}
static bool smooth(U value, U largest) {
    for (U q : primes) {
        if (q > largest || q > value / q) break;
        while (value % q == 0) value /= q;
    }
    return value <= largest;
}
static std::vector<U> factor(U value) {
    std::vector<U> result;
    for (U q : primes) {
        if (q > value / q) break;
        if (value % q) continue;
        result.push_back(q);
        do { value /= q; } while (value % q == 0);
    }
    if (value > 1) result.push_back(value);
    return result;
}
static std::vector<U> acceptable(U k) {
    std::vector<U> result;
    for (U q : factor(k))
        if (smooth(k / q + 1, q)) result.push_back(q);
    return result;
}
static void visit(U s) {
    ++leaves;
    if (s <= min_product) return;
    const U m = s - 1;
    const U k = p * m;
    if (k >= best) return;
    ++large_m;
    U remainder = m;
    for (unsigned i = 0; i <= pindex; ++i) {
        const U q = primes[i];
        while (remainder % q == 0) remainder /= q;
        if (remainder < min_product) return;
    }
    if (remainder < min_product) return;
    std::vector<U> factors;
    for (unsigned i = pindex + 1; i < primes.size(); ++i) {
        const U q = primes[i];
        if (q > remainder / q) break;
        const unsigned needed = target - 1 > factors.size()
            ? target - 1 - static_cast<unsigned>(factors.size()) : 0;
        if (needed && !power_le(q, needed, remainder)) return;
        if (remainder % q) continue;
        factors.push_back(q);
        do { remainder /= q; } while (remainder % q == 0);
    }
    if (remainder > 1) factors.push_back(remainder);
    if (factors.size() < target - 1) return;
    ++factor_candidates;
    unsigned hits = 1;
    for (U q : factors) {
        ++hit_checks;
        if (smooth(k / q + 1, q)) ++hits;
    }
    if (hits < target) return;
    auto all = acceptable(k);
    require(all.size() >= target, "Inconsistent independent acceptable-prime recount.");
    std::cout << "WITNESS k=" << k << " count=" << all.size() << " primes=";
    for (U q : all) std::cout << q << ',';
    std::cout << std::endl;
    if (all.size() == target) best = k;
}
// Exact range restriction: s<=min_product cannot supply four distinct
// larger prime factors in s-1. Jump directly to the first eligible 2-power.
static unsigned width(U n) {
    if (!n) return 0;
#ifdef _MSC_VER
    unsigned long index; _BitScanReverse64(&index,n); return index+1;
#else
    return 64-static_cast<unsigned>(__builtin_clzll(n));
#endif
}
static void generate(int index, U value) {
    if (index == 0) {
        const unsigned shift=width(min_product/value);
        if (shift>=64 || value>(smooth_limit>>shift)) return;
        value <<= shift;
        for (;;) {
            visit(value);
            if (value>smooth_limit/2) break;
            value *= 2;
        }
        return;
    }
    if (index < 0) { visit(value); return; }
    const U q = primes[static_cast<unsigned>(index)];
    for (;;) {
        generate(index - 1, value);
        if (value > smooth_limit / q) break;
        value *= q;
    }
}
static U multiples=0, quadruples=0;
static void choose_larger(unsigned first,unsigned count,U product) {
    const U limit=smooth_limit-1;
    if(count==0) {
        ++quadruples;
        for(U m=product;;m+=product) {
            ++multiples;
            if(smooth(m+1,p))visit(m+1);
            if(m>limit-product)break;
        }
        return;
    }
    for(unsigned i=first;i<primes.size();++i) {
        U q=primes[i];
        if(!power_le(q,count,limit/product))break;
        choose_larger(i+1,count-1,product*q);
    }
}
int main(int argc, char** argv) {
    try {
        require(argc == 2 || argc == 3, "Usage: GreatestFactorFive LIMIT [TARGET=5]");
        X = std::stoull(argv[1]);
        if (argc == 3) target = static_cast<unsigned>(std::stoul(argv[2]));
        require(X >= 2 && X <= 1000000000000000ULL, "Supported limit: 2..10^15.");
        require(target >= 2 && target <= 5, "Supported targets: 2..5.");
        best = X + 1;
        const auto started = std::chrono::steady_clock::now();
        sieve(std::max<U>(1000, isqrt(X)));
        // A few extra primes make the next-prime lower bound valid even
        // for the target=2 validation mode at a sieve endpoint.
        U next = primes.back() + 1;
        for (unsigned extra = 0; extra < target; ++next) {
            bool prime = true;
            for (U q : primes) {
                if (q > next / q) break;
                if (next % q == 0) { prime = false; break; }
            }
            if (prime) { primes.push_back(static_cast<unsigned>(next)); ++extra; }
        }
        for (pindex = 0; pindex + target - 1 < primes.size(); ++pindex) {
            p = primes[pindex];
            if (!power_le(p, target, best - 1)) break;
            min_product = 1;
            for (unsigned j = 1; j < target; ++j) {
                if (min_product > (best - 1) / p / primes[pindex + j]) {
                    min_product = best;
                    break;
                }
                min_product *= primes[pindex + j];
            }
            smooth_limit = (best - 1) / p + 1;
            if (min_product >= smooth_limit) continue;
            leaves = large_m = factor_candidates = hit_checks = 0;
            const bool high_prime_method = target == 5 && p >= 149;
            multiples = quadruples = 0;
            if (high_prime_method) {
                // Every candidate has four distinct larger prime divisors.
                // The remaining cofactor is unrestricted, retaining prime powers
                // and all ineligible prime factors. Duplicate visits are harmless.
                const U min_three = static_cast<U>(primes[pindex+1])
                    * primes[pindex+2] * primes[pindex+3];
                require((smooth_limit-1)/min_three <= primes.back(),
                        "Sieve too short for four-prime enumeration.");
                choose_larger(pindex+1, 4, 1);
            } else {
                generate(static_cast<int>(pindex), 1);
            }
            const double seconds = std::chrono::duration<double>(
                std::chrono::steady_clock::now() - started).count();
            std::cout << "ROW p=" << p << " method=" << (high_prime_method ? "four-primes" : "smooth")
                      << " proposals=" << (high_prime_method ? multiples : leaves)
                      << " quadruples=" << quadruples << " smooth=" << leaves << " large=" << large_m
                      << " four_or_more_factors=" << factor_candidates << " hit_checks=" << hit_checks
                      << " best=" << (best <= X ? best : 0) << " seconds=" << seconds << std::endl;
        }
        std::cout << "SUCCESS target=" << target << " limit=" << X << " minimum="
                  << (best <= X ? best : 0) << " sieve_primes=" << primes.size() << std::endl;
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "FAILURE: " << e.what() << std::endl;
        return 1;
    }
}
