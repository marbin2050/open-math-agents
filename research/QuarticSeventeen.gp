\\ Exhaustive quartic calculation for t^4 + 72 = 17*w^2.
\\ Run: gp -f -q QuarticSeventeen.gp
\\ Every thueinit(P,1) uses the unconditional flag.

check(c, message) = if(!c, error(message));
hom(P,a,b) = sum(j=0,4,polcoef(P,j)*a^j*b^(4-j));

main() = {
  my(P=[9*x^4-54*x^3-108*x^2-300*x-236,
        144*x^4-162*x^3+54*x^2-42*x-26],T,M,C,S,R,g,r,s,A,B,U,a,b,u,v,t,w);
  print("PARI version = ",version());
  print("Every initialization uses flag 1 (unconditional).");
  for(i=1,2,
    check(polisirreducible(P[i]),"irreducibility");
    if(i==1,
      A=-3*x^2-6; B=6*x+8; U=3*x^2+8*x-6,
      A=9*x^2-6*x-1; B=3*x^2+3; U=-3*x^2-10*x+3
    );
    check(A^2+3*A*B-2*B^2==P[i],"form expansion");
    check(3*A^2-8*A*B-6*B^2==if(i==1,3*U^2,-3*U^2),"conic identity");
    T=thueinit(P[i],1);
    C=pollead(P[i]); M=C^3*subst(P[i],x,x/C);
    check(pollead(M)==1 && denominator(M)==1,"monic integral transform");
    check(subst(M,x,C*x)==C^3*P[i],"monic transform identity");
    M=thueinit(M,1);
    fordiv(102,g,
      S=thue(T,g^2);
      R=thue(M,C^3*g^2);
      R=apply(z->[z[1]/C,z[2]],select(z->z[1]%C==0,R));
      check(Set(S)==Set(R),"direct/monic disagreement");
      print("form = ",i,"; g = ",g,"; solutions = ",S);
      for(j=1,#S,
        r=S[j][1]; s=S[j][2];
        check(hom(P[i],r,s)==g^2,"homogeneous substitution");
        if(i==1,
          A=-3*r^2-6*s^2; B=6*r*s+8*s^2; U=3*r^2+8*r*s-6*s^2,
          A=9*r^2-6*r*s-s^2; B=3*r^2+3*s^2; U=-3*r^2-10*r*s+3*s^2
        );
        if(gcd(r,s)==1 && gcd(A,B)==g && U%g==0,
          a=A/g; b=B/g; u=abs(U/g); v=a^2+2*b^2; t=3*u; w=3*v;
          check(a^2+3*a*b-2*b^2==1,"quadratic norm");
          check(9*u^4+8==17*v^2,"reduced equation");
          check(t^4+72==17*w^2,"original equation");
          print("  recovered [a,b,u,v,t,w] = ",[a,b,u,v,t,w]);
          check(t==3 && w==3,"classification")
        )
      )
    )
  );
  check(isprime(17) && isprime(19),"factor primes");
  check(4*3^4-1==17*19,"original n");
  fordiv(323,d,check(issquare(d+323/d),"all factor pairs for n=323"));
  print("SUCCESS: all sixteen Thue equations exhausted; |t|=|w|=3.");
  print("SUCCESS: n=323 satisfies every positive factor-pair square test.");
};
iferr(main(),E,print("FAILURE: ",E);quit(1));
quit(0);
