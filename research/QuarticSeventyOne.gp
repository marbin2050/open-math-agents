\\ Exact 71-divisor slice: 36*s^4+35=71*v^2.
\\ Run: gp -f -q QuarticSeventyOne.gp
\\ Every thueinit(P,1) uses the unconditional flag.

check(c,message)=if(!c,error(message));
hom(P,r,z)=sum(j=0,4,polcoef(P,j)*r^j*z^(4-j));

main()={
  my(A=-3*x^2-105,B=6*x+35,U=3*x^2+35*x-105,
     F=9*x^4-216*x^3-1890*x^2-22260*x-75950,
     T,M,C,S,R,a,b,s,v,t,w,g,sign,r,z,actualg,found=List(),n,L,
     forms=List(),cc,omega=Mod(y,y^2-y+9));
  print("PARI version = ",version());
  print("Every initialization uses flag 1 (unconditional).");
  for(aa=1,3,for(bb=-aa,aa,
    if((bb^2+35)%(4*aa)==0,
      cc=(bb^2+35)/(4*aa);
      if(aa<=cc&&((aa!=cc&&abs(bb)!=aa)||bb>=0),listput(forms,[aa,bb,cc]))
    )
  ));
  check(Vec(forms)==[[1,1,9],[3,1,3]],"reduced forms of discriminant -35");
  check(qfbclassno(-35)==2,"class-number crosscheck");
  check((3*x+omega)^2/omega==x^2+6*x+(1-x^2)*omega,"nonprincipal square identity");
  check(kronecker(2,5)==-1&&kronecker(-2,5)==-1,"nonprincipal local obstruction");
  check(A^2+12*A*B-35*B^2==F,"quartic expansion");
  check(3*A^2-35*A*B-105*B^2==3*U^2,"conic identity");
  L=6*x+35;
  check(12*A+L^2-70*L==-2485,"gcd identity");
  check((6*x-35)^2-12*(3*x^2-35*x-105)==2485,"negative-unit norm identity");
  check(polisirreducible(F),"irreducibility");
  T=thueinit(F,1);
  C=pollead(F);M=C^3*subst(F,x,x/C);
  check(pollead(M)==1&&denominator(M)==1,"monic integral transform");
  check(subst(M,x,C*x)==C^3*F,"monic transform identity");
  M=thueinit(M,1);
  fordiv(7455,g,
    forstep(sign=-1,1,2,
      S=thue(T,sign*g^2);
      R=thue(M,C^3*sign*g^2);
      R=apply(q->[q[1]/C,q[2]],select(q->q[1]%C==0,R));
      check(Set(S)==Set(R),"direct/monic disagreement");
      print("g = ",g,"; sign = ",sign,"; solutions = ",S);
      for(j=1,#S,
        r=S[j][1];z=S[j][2];
        check(hom(F,r,z)==sign*g^2,"homogeneous substitution");
        A=-3*r^2-105*z^2;B=6*r*z+35*z^2;U=3*r^2+35*r*z-105*z^2;
        actualg=gcd(A,B);
        if(gcd(r,z)==1&&actualg==g&&U%g==0,
          a=A/g;b=B/g;s=abs(U/g);v=a^2+35*b^2;t=6*s;w=6*v;
          check(a^2+12*a*b-35*b^2==sign,"imaginary coefficient");
          check(3*a^2-35*a*b-105*b^2==3*s^2,"recovered conic");
          check(36*s^4+35==71*v^2,"reduced equation");
          check(t^4+1260==71*w^2,"original equation");
          check(s==1&&v==1&&t==6&&w==6,"classification");
          listput(found,[t,w]);
          print("  recovered [a,b,s,v,t,w] = ",[a,b,s,v,t,w]);
          n=4*t^4-1;
          print("  normalized n = ",n,"; factors = ",factor(n));
          fordiv(n,d,check(issquare(d+n/d),"every positive factor-pair sum"))
        ,
          print("  discarded: gcd(r,z)=",gcd(r,z)," actualg=",actualg," Umodg=",U%g)
        )
      )
    )
  );
  check(Set(Vec(found))==[[6,6]],"complete reconstructed list");
  print("RECOVERED_POSITIVE_PAIRS = ",Set(Vec(found)));
  print("SUCCESS: all 32 direct Thue equations and all 32 monic crosschecks completed.");
  print("SUCCESS: |s|=|v|=1; the normalized P slice is n=5183.");
};
iferr(main(),E,print("FAILURE: ",E);quit(1));
quit(0);
