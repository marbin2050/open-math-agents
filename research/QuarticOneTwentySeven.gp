\\ Exact 127-divisor slice: 36*r^4+7=127*v^2.
\\ Run: gp -f -q QuarticOneTwentySeven.gp
\\ All thueinit(P,1) calls use the unconditional flag.

check(c,message)=if(!c,error(message));

main()={
  my(A=-3*x^2-6*x+25,B=3*x^2+4,U=-3*x^2+29*x+4,
     P=306*x^4+180*x^3-162*x^2+1284*x-3139,
     T,M,C,S,R,g,sign,L,calls=0);
  print("PARI version = ",version());
  print("All initializations use flag 1 (unconditional).");
  check(8^2+7*3^2==127,"prime norm");
  forstep(aa=1,7,2,forstep(bb=1,7,2,
    check((3*aa^2+16*aa*bb-21*bb^2)%8==6,"half-integral exclusion")
  ));
  check(kronecker(3,7)==-1,"positive conic exclusion");
  check(3*A^2+16*A*B-21*B^2==-P,"form expansion");
  check(4*A^2-21*A*B-28*B^2==-3*U^2,"negative conic identity");
  L=6*x-29;
  check(A==-B-L,"linear gcd identity");
  check(12*B==L^2+58*L+889,"quadratic gcd identity");
  check(polisirreducible(P),"irreducibility");
  T=thueinit(P,1);
  C=pollead(P);M=C^3*subst(P,x,x/C);
  check(pollead(M)==1 && denominator(M)==1,"monic integral transform");
  check(subst(M,x,C*x)==C^3*P,"monic transform identity");
  M=thueinit(M,1);
  fordiv(2667,g,
    forstep(sign=-1,1,2,
      S=thue(T,sign*g^2);calls++;
      R=thue(M,C^3*sign*g^2);
      R=apply(y->[y[1]/C,y[2]],select(y->y[1]%C==0,R));
      check(Set(S)==Set(R),"direct/monic disagreement");
      print("g = ",g,"; sign = ",sign,"; solutions = ",S);
      check(#S==0,"unexpected Thue solution")
    )
  );
  check(8^4+4032==127*8^2,"unrestricted t=8 example");
  print("SUCCESS: ",calls," direct Thue equations and ",calls," monic crosschecks completed.");
  print("SUCCESS: no integer solutions of 36*r^4+7=127*v^2.");
};
iferr(main(),E,print("FAILURE: ",E);quit(1));
quit(0);
