// Exact finite evidence for OEIS A287616's uniqueness conjecture.
// Contributed by @marbin2050 with Codex assistance. Single-threaded C++17.
// A global bitset records existence of T(x)+P(y); blocked bitsets certify
// two different z values. Exact small counts handle the seven exceptions.
// For each z, prime-square target classes that could admit a common divisor
// of (2x+1,6y+1,10z+1) are masked, certifying primitive witnesses as well.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

#ifdef _WIN32
#define NOMINMAX
#include <windows.h>
#include <psapi.h>
#ifdef _MSC_VER
#pragma comment(lib, "Psapi.lib")
#endif
#endif

using U64 = std::uint64_t;
using U32 = std::uint32_t;
using Clock = std::chrono::steady_clock;

static void require(bool test, const std::string& message) {
    if (!test) throw std::runtime_error(message);
}
static double seconds(Clock::time_point start) {
    return std::chrono::duration<double>(Clock::now()-start).count();
}
static U64 triangle(U64 x) { return x*(x+1)/2; }
static U64 pentagon(U64 y) { return y*(3*y+1)/2; }
static U64 heptagon(U64 z) { return z*(5*z+1)/2; }
static std::vector<U64> values(U64 bound, U64 (*polynomial)(U64)) {
    std::vector<U64> result;
    for (U64 j=0; polynomial(j)<=bound; ++j) result.push_back(polynomial(j));
    return result;
}
static U64 low_mask(unsigned bits) {
    return bits==64 ? ~U64(0) : (U64(1)<<bits)-1;
}

struct Binary {
    U64 bound;
    std::vector<U64> bits;
    U64 pairs=0;
    explicit Binary(U64 limit, bool progress=false) : bound(limit), bits(static_cast<std::size_t>(limit/64+1), 0) {
        const auto start=Clock::now();
        const auto ts=values(limit, triangle);
        const auto ps=values(limit, pentagon);
        for (std::size_t x=0; x<ts.size(); ++x) {
            const auto end=std::upper_bound(ps.begin(), ps.end(), limit-ts[x]);
            for (auto it=ps.begin(); it!=end; ++it) {
                const U64 n=ts[x]+*it;
                bits[static_cast<std::size_t>(n/64)] |= U64(1)<<(n%64);
                ++pairs;
            }
            if (progress && (x%4096==0 || x+1==ts.size()))
                std::cout << "BINARY_PROGRESS x=" << x << "/" << ts.size()-1
                          << " pairs=" << pairs << " seconds=" << seconds(start) << std::endl;
        }
    }
    bool test(U64 n) const {
        return n<=bound && ((bits[static_cast<std::size_t>(n/64)]>>(n%64))&1)!=0;
    }
    // The i-th output bit represents B(start+i), with zero outside [0,bound].
    U64 window(std::int64_t start) const {
        if (start<0) {
            if (start<=-64) return 0;
            return bits[0]<<static_cast<unsigned>(-start);
        }
        const U64 pos=static_cast<U64>(start);
        const std::size_t word=static_cast<std::size_t>(pos/64);
        if (word>=bits.size()) return 0;
        const unsigned shift=static_cast<unsigned>(pos%64);
        U64 result=bits[word]>>shift;
        if (shift!=0 && word+1<bits.size()) result |= bits[word+1]<<(64-shift);
        return result;
    }
};

struct BlockResult {
    U64 uncovered=0, last_z=0, updates=0;
    std::vector<U64> examples;
};

struct BadClass { U64 modulus, residue; };

static std::vector<BadClass> primitive_exclusions(U64 z) {
    std::vector<BadClass> result;
    U64 remaining=10*z+1;
    const auto add=[&result](U64 p) {
        if (p<7) return; // M=120n+23 is prime to 2,3,5.
        const U64 square=p*p;
        require(square%120==1 || square%120==49, "Unexpected prime square class");
        const U64 multiplier=square%120==1 ? 23 : 47;
        result.push_back({square,(multiplier*square-23)/120});
    };
    for (U64 p=2; p*p<=remaining; ++p) if (remaining%p==0) {
        add(p);
        do { remaining/=p; } while (remaining%p==0);
    }
    if (remaining>1) add(remaining);
    return result;
}

static U64 primitive_mask(U64 incoming, U64 first, const std::vector<BadClass>& exclusions) {
    for (const auto& bad : exclusions) {
        U64 offset=bad.residue+bad.modulus-first%bad.modulus;
        if (offset>=bad.modulus) offset-=bad.modulus;
        for (; offset<64; offset+=bad.modulus) incoming &= ~(U64(1)<<offset);
    }
    return incoming;
}

static BlockResult block(const Binary& binary, U64 lo, U64 hi, std::int64_t exempt,
                         bool primitive_safe, std::vector<U64>* final_twos=nullptr) {
    require(lo<=hi && hi<=binary.bound, "Invalid block endpoints");
    const std::size_t words=static_cast<std::size_t>((hi-lo)/64+1);
    std::vector<U64> ones(words, 0), twos(words, 0);
    std::vector<U32> active;
    active.reserve(words);
    for (std::size_t i=0; i<words; ++i) {
        const U64 first=lo+64*static_cast<U64>(i);
        const unsigned valid=static_cast<unsigned>(std::min<U64>(64, hi-first+1));
        twos[i]=~low_mask(valid);
        if (exempt>=0 && static_cast<U64>(exempt)>=first) {
            const unsigned excluded=static_cast<unsigned>(std::min<U64>(64, static_cast<U64>(exempt)-first+1));
            twos[i] |= low_mask(excluded);
        }
        if (twos[i]!=~U64(0)) active.push_back(static_cast<U32>(i));
    }
    BlockResult result;
    for (U64 z=0; !active.empty() && heptagon(z)<=hi; ++z) {
        const U64 hz=heptagon(z);
        const auto exclusions=primitive_safe ? primitive_exclusions(z) : std::vector<BadClass>{};
        std::size_t remaining=0;
        for (U32 index : active) {
            const std::size_t i=static_cast<std::size_t>(index);
            const std::int64_t start=static_cast<std::int64_t>(lo+64*static_cast<U64>(i))-
                                     static_cast<std::int64_t>(hz);
            const U64 incoming=primitive_mask(binary.window(start),lo+64*static_cast<U64>(i),exclusions);
            twos[i] |= ones[i]&incoming;
            ones[i] |= incoming;
            if (twos[i]!=~U64(0)) active[remaining++]=index;
        }
        result.updates+=static_cast<U64>(active.size());
        active.resize(remaining);
        result.last_z=z;
    }
    for (U32 index : active) {
        const std::size_t i=static_cast<std::size_t>(index);
        U64 missing=~twos[i];
        for (unsigned j=0; j<64; ++j) {
            if (((missing>>j)&1)!=0) {
                ++result.uncovered;
                if (result.examples.size()<16) result.examples.push_back(lo+64*static_cast<U64>(i)+j);
            }
        }
    }
    if (final_twos) *final_twos=std::move(twos);
    return result;
}

static std::vector<U32> literal(U64 bound, std::vector<U32>* primitive=nullptr) {
    std::vector<U32> counts(static_cast<std::size_t>(bound+1), 0);
    if (primitive) primitive->assign(static_cast<std::size_t>(bound+1),0);
    const auto ts=values(bound, triangle), ps=values(bound, pentagon), hs=values(bound, heptagon);
    for (std::size_t z=0; z<hs.size(); ++z) for (std::size_t y=0; y<ps.size(); ++y) {
        const U64 hz=hs[z], py=ps[y];
        if (hz+py>bound) break;
        for (std::size_t x=0; x<ts.size(); ++x) {
            const U64 tx=ts[x];
            if (hz+py+tx>bound) break;
            ++counts[static_cast<std::size_t>(hz+py+tx)];
            if (primitive && std::gcd(std::gcd(2*static_cast<U64>(x)+1,6*static_cast<U64>(y)+1),
                                      10*static_cast<U64>(z)+1)==1)
                ++(*primitive)[static_cast<std::size_t>(hz+py+tx)];
        }
    }
    return counts;
}

static void self_test() {
    for (U64 nmax : {U64(0), U64(1), U64(22), U64(23), U64(63), U64(64), U64(65), U64(10003), U64(20000)}) {
        const Binary binary(nmax);
        std::vector<U32> pairs(static_cast<std::size_t>(nmax+1), 0);
        for (U64 x=0; triangle(x)<=nmax; ++x)
            for (U64 y=0; triangle(x)+pentagon(y)<=nmax; ++y)
                ++pairs[static_cast<std::size_t>(triangle(x)+pentagon(y))];
        std::vector<U32> convolution_counts(static_cast<std::size_t>(nmax+1), 0);
        std::vector<U32> distinct_z(static_cast<std::size_t>(nmax+1), 0);
        std::vector<U32> safe_z(static_cast<std::size_t>(nmax+1), 0);
        for (U64 z=0; heptagon(z)<=nmax; ++z) {
            const auto exclusions=primitive_exclusions(z);
            for (U64 n=heptagon(z); n<=nmax; ++n) {
                convolution_counts[static_cast<std::size_t>(n)]+=pairs[static_cast<std::size_t>(n-heptagon(z))];
                if (pairs[static_cast<std::size_t>(n-heptagon(z))]!=0) {
                    ++distinct_z[static_cast<std::size_t>(n)];
                    if ((primitive_mask(1,n,exclusions)&1)!=0) ++safe_z[static_cast<std::size_t>(n)];
                }
            }
            for (U64 x=0; triangle(x)+heptagon(z)<=nmax; ++x)
                for (U64 y=0; triangle(x)+pentagon(y)+heptagon(z)<=nmax; ++y) {
                    const U64 n=triangle(x)+pentagon(y)+heptagon(z);
                    if ((primitive_mask(1,n,exclusions)&1)!=0)
                        require(std::gcd(std::gcd(2*x+1,6*y+1),10*z+1)==1,
                                "Primitive mask admitted a nonprimitive actual witness");
                }
        }
        std::vector<U32> primitive_counts;
        require(convolution_counts==literal(nmax,&primitive_counts), "Literal/convolution counts disagree");
        const std::array<U64,7> expected_exceptions={0,1,2,4,7,9,22};
        for (U64 n=0; n<=nmax; ++n) {
            require(primitive_counts[static_cast<std::size_t>(n)]!=0, "Primitive self-test zero");
            require((primitive_counts[static_cast<std::size_t>(n)]==1)==
                    (std::find(expected_exceptions.begin(),expected_exceptions.end(),n)!=expected_exceptions.end()), "Primitive self-test uniqueness mismatch");
        }
        for (std::int64_t start=-130; start<=static_cast<std::int64_t>(nmax)+130; ++start) {
            U64 expected=0;
            for (unsigned i=0; i<64; ++i) {
                const std::int64_t pos=start+i;
                if (pos>=0 && binary.test(static_cast<U64>(pos))) expected |= U64(1)<<i;
            }
            require(binary.window(start)==expected, "Shifted bit window mismatch");
        }
        for (U64 width : {U64(1), U64(63), U64(64), U64(65), U64(127), U64(256)}) {
            for (bool primitive_safe : {false,true}) for (U64 lo=0; lo<=nmax; lo+=width) {
                const U64 hi=std::min(nmax,lo+width-1);
                std::vector<U64> twos;
                block(binary,lo,hi,-1,primitive_safe,&twos);
                for (U64 n=lo; n<=hi; ++n) {
                    const U64 offset=n-lo;
                    require(((twos[static_cast<std::size_t>(offset/64)]>>(offset%64))&1)==
                            static_cast<U64>((primitive_safe ? safe_z : distinct_z)[static_cast<std::size_t>(n)]>=2),
                            "Blocked two-distinct-z mask mismatch");
                }
            }
        }
    }
    std::cout << "SELF_TEST passed literal/convolution, primitive gcd/masks through20000, negative/crossword windows, inclusive endpoints, block widths 1/63/64/65/127/256" << std::endl;
}

static void compare_bfile(const std::string& path, const std::vector<U32>& counts) {
    std::ifstream input(path);
    require(static_cast<bool>(input), "Cannot open OEIS b-file");
    std::string line;
    U64 next=0, compared=0;
    while (std::getline(input,line)) {
        const auto first=line.find_first_not_of(" \t\r");
        if (first==std::string::npos || line[first]=='#') continue;
        std::istringstream row(line);
        U64 n=0,value=0;
        require(static_cast<bool>(row>>n>>value), "Malformed b-file row");
        require(n==next++, "Nonconsecutive b-file row");
        if (n<counts.size()) {
            require(counts[static_cast<std::size_t>(n)]==value, "OEIS b-file count mismatch at "+std::to_string(n));
            ++compared;
        }
    }
    require(next==10001, "Expected the official rows 0 through 10000");
    std::cout << "OEIS_MATCH rows=" << compared << " official_last_index=" << next-1 << std::endl;
}

static U64 peak_working_set() {
#ifdef _WIN32
    PROCESS_MEMORY_COUNTERS counters{};
    counters.cb=static_cast<DWORD>(sizeof(counters));
    if (GetProcessMemoryInfo(GetCurrentProcess(), &counters, counters.cb))
        return static_cast<U64>(counters.PeakWorkingSetSize);
#endif
    return 0;
}

int main(int argc, char** argv) {
    try {
        U64 bound=100000000, width=U64(1)<<22;
        bool test_only=false;
        std::string bfile;
        for (int i=1; i<argc; ++i) {
            const std::string option=argv[i];
            if (option=="--self-test") test_only=true;
            else if (option=="--bound" && i+1<argc) bound=std::stoull(argv[++i]);
            else if (option=="--block-bits" && i+1<argc) width=std::stoull(argv[++i]);
            else if (option=="--bfile" && i+1<argc) bfile=argv[++i];
            else throw std::runtime_error("Usage: --bound N --block-bits B --bfile PATH --self-test");
        }
        require(bound<=1000000000, "This validated implementation is bounded by 10^9");
        require(width>0 && width<=(U64(1)<<24), "Block width outside (0,2^24]");
        const auto start=Clock::now();
        std::cout << std::fixed << std::setprecision(3);
        self_test();
        if (test_only) return 0;
        const U64 base=std::min<U64>(bound,10000);
        std::vector<U32> primitive_counts;
        const auto counts=literal(base,&primitive_counts);
        const std::array<U64,7> expected={0,1,2,4,7,9,22};
        std::vector<U64> unique;
        for (U64 n=0; n<=base; ++n) {
            require(counts[static_cast<std::size_t>(n)]!=0, "Unexpected unrepresented small integer");
            if (counts[static_cast<std::size_t>(n)]==1) unique.push_back(n);
        }
        std::vector<U64> filtered;
        for (U64 n : expected) if (n<=base) filtered.push_back(n);
        require(unique==filtered, "Small uniqueness classification failed");
        std::cout << "BASE_EXACT inclusive=" << base << " zeros=0 unique=";
        for (U64 n : unique) std::cout << n << ",";
        std::cout << " endpoint_count=" << counts.back() << std::endl;
        std::vector<U64> primitive_unique;
        for (U64 n=0; n<=base; ++n) {
            require(primitive_counts[static_cast<std::size_t>(n)]!=0, "Unexpected primitive small zero");
            if (primitive_counts[static_cast<std::size_t>(n)]==1) primitive_unique.push_back(n);
        }
        require(primitive_unique==filtered, "Small primitive uniqueness classification failed");
        std::cout << "BASE_PRIMITIVE_EXACT inclusive=" << base << " zeros=0 unique=";
        for (U64 n : primitive_unique) std::cout << n << ",";
        std::cout << " endpoint_count=" << primitive_counts.back() << std::endl;
        if (!bfile.empty()) compare_bfile(bfile,counts);
        const auto binary_start=Clock::now();
        const Binary binary(bound,true);
        std::cout << "BINARY_COMPLETE pairs=" << binary.pairs << " bytes=" << binary.bits.size()*sizeof(U64)
                  << " seconds=" << seconds(binary_start) << std::endl;
        const auto scan_start=Clock::now();
        U64 blocks=0, updates=0, max_z=0, uncovered=0;
        for (U64 lo=0; lo<=bound; lo+=width) {
            const U64 hi=std::min(bound,lo+width-1);
            const auto result=block(binary,lo,hi,static_cast<std::int64_t>(base),true);
            updates+=result.updates;
            max_z=std::max(max_z,result.last_z);
            uncovered+=result.uncovered;
            if (result.uncovered!=0) {
                std::cout << "NOT_CERTIFIED_BY_DISTINCT_Z block=" << lo << ":" << hi << " count=" << result.uncovered << " examples=";
                for (U64 n : result.examples) std::cout << n << ",";
                std::cout << std::endl;
            }
            ++blocks;
            if (blocks%16==0 || hi==bound)
                std::cout << "SCAN_PROGRESS inclusive=" << hi << " blocks=" << blocks << " max_z=" << max_z
                          << " uncovered=" << uncovered << " seconds=" << seconds(scan_start) << std::endl;
        }
        require(uncovered==0, "Some large integers lack the stronger two-distinct-z certificate; no classification claimed");
        std::cout << "TWO_DISTINCT_PRIMITIVE_Z_CERTIFIED from=" << base+1 << " through=" << bound << " max_z=" << max_z
                  << " word_updates=" << updates << " scan_seconds=" << seconds(scan_start) << std::endl;
        std::cout << "RANGE_CERTIFIED inclusive=0:" << bound << " zeros=0 exactly_one=";
        for (U64 n : filtered) std::cout << n << ",";
        std::cout << std::endl;
        std::cout << "PRIMITIVE_RANGE_CERTIFIED inclusive=0:" << bound << " zeros=0 exactly_one=";
        for (U64 n : filtered) std::cout << n << ",";
        std::cout << std::endl;
        std::cout << "RESOURCE single_thread=1 wall_seconds=" << seconds(start)
                  << " cpu_seconds=" << static_cast<double>(std::clock())/CLOCKS_PER_SEC
                  << " peak_working_set_bytes=" << peak_working_set() << std::endl;
        std::cout << "SUCCESS" << std::endl;
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "FAILURE " << error.what() << std::endl;
        return 1;
    }
}
