\\ Exhaustive quartic calculation for t^4 + 12 = 7*w^2.
\\ Run with official PARI/GP 2.19.1: gp -f -q QuarticSevenThue.gp
\\ thueinit(P,1), including for the monic cross-check, is unconditional.

check(c, message) = if(!c, error(message));
mul21(z,v) = [z[1]*v[1]+5*z[2]*v[2], z[1]*v[2]+z[2]*v[1]+z[2]*v[2]];
norm21(z) = z[1]^2+z[1]*z[2]-5*z[2]^2;
pow21(z,n) = {my(v=[1,0]); for(j=1,n,v=mul21(v,z)); v};
hom(P,a,b) = sum(j=0,4,polcoef(P,j)*a^j*b^(4-j));

main() = {
  my(eps=[2,1],lambda=[3,1],z,P,E,T,c,Q,U,S,R,B,A,s,u);
  print("PARI version = ",version());
  print("Every initialization uses flag 1 (unconditional).");
  P=[x^4+16*x^3+54*x^2+116*x+74,
     6*x^4+68*x^3+282*x^2+528*x+367,
     29*x^4+324*x^3+1356*x^2+2524*x+1761,
     139*x^4+1552*x^3+6498*x^2+12092*x+8438];
  E=[[[ -1,0],[1,0]],[],[],[]];
  check(norm21(eps)==1 && norm21(lambda)==7,"initial norms");
  for(i=1,4,
    z=mul21(lambda,pow21(eps,i-1));
    check(mul21(z,pow21([x,1],4))[2]==P[i],"form expansion");
    check(polisirreducible(P[i]),"irreducibility");
    print("i = ",i-1,"; lambda*epsilon^i = ",z,"; P = ",P[i]);
    T=thueinit(P[i],1);
    c=pollead(P[i]); Q=c^3*subst(P[i],x,x/c);
    check(pollead(Q)==1 && denominator(Q)==1,"monic integral transform");
    check(subst(Q,x,c*x)==c^3*P[i],"monic transform identity");
    U=thueinit(Q,1);
    print("  monic Q = ",Q,"; leading coefficient c = ",c);
    forstep(sign=-1,1,2,
      S=thue(T,sign);
      R=thue(U,sign*c^3);
      print("  sign ",sign,"; direct = ",S,"; monic raw = ",R);
      R=apply(v->[v[1]/c,v[2]],select(v->v[1]%c==0,R));
      check(Set(S)==Set(R),"direct/monic disagreement");
      if(sign==1,check(S==E[i],"unexpected positive solutions"),
        check(S==if(i==4,[[-3,1],[3,-1]],[]),"unexpected negative solutions"));
      for(j=1,#S,
        check(hom(P[i],S[j][1],S[j][2])==sign,"homogeneous substitution");
        B=mul21(z,pow21(S[j],4)); A=sign*B;
        check(A[2]==1,"omega coefficient");
        s=abs(norm21(S[j]));
        check((2*A[1]+A[2])%7==0,"trace divisibility");
        u=(2*A[1]+A[2])/7;
        check(7*u^2-4*s^4==3,"reduced equation");
        check((2*s)^4+12==7*(2*u)^2,"original equation");
        check(s==1,"classification");
        print("    [a,b] = ",S[j],"; A = ",A,
              "; [s,u,t,w] = ",[s,u,2*s,2*u]);
      );
    );
  );
  print("SUCCESS: all eight Thue equations exhausted; every candidate has t=2.");
};
iferr(main(),E,print("FAILURE: ",E);quit(1));
quit(0);
