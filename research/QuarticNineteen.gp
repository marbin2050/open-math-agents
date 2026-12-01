\\ Exact 19-divisor slice calculation: 9*u^4+10=19*v^2.
\\ Run: gp -f -q QuarticNineteen.gp
\\ Every thueinit(P,1) uses the unconditional flag.

check(c,message)=if(!c,error(message));
hom(P,r,s)=sum(j=0,4,polcoef(P,j)*r^j*s^(4-j));

main()={
  my(A=-3*x^2-30,B=6*x+20,U=3*x^2+20*x-30,
     F=9*x^4-108*x^3-540*x^2-3480*x-6700,
     T,M,C,S,R,a,b,u,v,t,w,g,sign,r,s,actualg,found=List(),n);
  print("PARI version = ",version());
  print("Every initialization uses flag 1 (unconditional).");
  check(A^2+6*A*B-10*B^2==F,"form expansion");
  check(3*A^2-30*B^2-20*A*B==3*U^2,"conic identity");
  check(3*A+(3*x+10)^2-20*(3*x+10)==-190,"gcd identity");
  check(polisirreducible(F),"irreducibility");
  T=thueinit(F,1);
  C=pollead(F);M=C^3*subst(F,x,x/C);
  check(pollead(M)==1&&denominator(M)==1,"monic integral transform");
  check(subst(M,x,C*x)==C^3*F,"monic transform identity");
  M=thueinit(M,1);
  fordiv(570,g,
    forstep(sign=-1,1,2,
      S=thue(T,sign*g^2);
      R=thue(M,C^3*sign*g^2);
      R=apply(z->[z[1]/C,z[2]],select(z->z[1]%C==0,R));
      check(Set(S)==Set(R),"direct/monic disagreement");
      print("g = ",g,"; sign = ",sign,"; solutions = ",S);
      for(j=1,#S,
        r=S[j][1];s=S[j][2];
        check(hom(F,r,s)==sign*g^2,"homogeneous substitution");
        A=-3*r^2-30*s^2;B=6*r*s+20*s^2;U=3*r^2+20*r*s-30*s^2;
        actualg=gcd(A,B);
        if(gcd(r,s)==1&&actualg==g&&U%g==0,
          a=A/g;b=B/g;u=abs(U/g);v=a^2+10*b^2;t=3*u;w=3*v;
          check(a^2+6*a*b-10*b^2==sign,"quadratic coefficient");
          check(3*a^2-30*b^2-20*a*b==3*u^2,"recovered conic");
          check(9*u^4+10==19*v^2,"reduced equation");
          check(t^4+90==19*w^2,"original equation");
          check(u==1&&v==1&&t==3&&w==3,"classification");
          listput(found,[t,w]);
          print("  recovered [a,b,u,v,t,w] = ",[a,b,u,v,t,w]);
          n=4*t^4-1;
          fordiv(n,d,check(issquare(d+n/d),"every positive factor-pair sum"));
          print("  normalized n = ",n,"; full P verified")
        ,
          print("  discarded: gcd(r,s)=",gcd(r,s)," actualg=",actualg," Umodg=",U%g)
        )
      )
    )
  );
  check(Set(Vec(found))==[[3,3]],"complete reconstructed list");
  print("RECOVERED_POSITIVE_PAIRS = ",Set(Vec(found)));
  print("SUCCESS: all 32 direct Thue equations and all 32 monic crosschecks completed.");
  print("SUCCESS: reduced equation has |u|=|v|=1; the normalized P slice is n=323.");
};
iferr(main(),E,print("FAILURE: ",E);quit(1));
quit(0);
