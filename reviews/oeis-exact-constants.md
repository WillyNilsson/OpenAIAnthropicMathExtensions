# OEIS exact asymptotic constants — discovery and handoff

17 December 2026. Directed by Willy Nilsson; mathematical work by ChatGPT (GPT-6.2). Original discovery conversation used web search and reasoning only, without computational mathematics or Lean. This later formalization is separate.

Sources: https://oeis.org/A243412 and https://oeis.org/A200029 (Le Duy Phuc conjectures, November 27, 2026). Related prior result: https://lefttosolve.com/p/oeis-a243366 (growth law, not exact constant).

## Written candidate argument
For Dyck paths avoiding UDUUDU, mark forbidden occurrences and use signed inclusion-exclusion clusters. The initial cluster has four upsteps and net height two; overlaps of lengths one and three append respectively three and two upsteps, each with net height one. Thus C(z,u)=-z^4 u^2/(1+(z^2+z^3)u). First-return decomposition yields F=1+zF^2-z^4F^3/(1+(z^2+z^3)F), hence the cubic in the Lean module. Its discriminant is z^2(1+z^2)Q(z). Compare Q with (1-4z)(1+2z-2z^2) on radius 0.3 by Rouché (candidate bounds 0.16 and 0.284). For A200029 the defining equation is A=1+zA^3+z^2A^2+z^3A; discriminant zP(z). Compare P with 4-27z on radius 0.2.

For a cubic with simple discriminant zero rho at a double root of the generating-function branch, the square-root transfer theorem gives pi K^2=-rho Delta'(rho)/(16(b(rho)^2-3a(rho)c(rho))^2). This follows from the discriminant product of squared root differences and the square-root coefficient asymptotic. Substitution yields the candidate constants:
- A243412: K^2=-(1+rho^2)Q'(rho)/(16 pi rho B(rho)^2).
- A200029: K^2=-P'(rho)/(16 pi (3-2rho^3)^2).

The polynomial certificates in Extensions/OeisExactConstants.lean are intended to identify these expressions with the published conjectures, using Q(rho)=0 or P(rho)=0 and d=1/rho.

## Status and supervisor handoff
Uncompiled Lean source; no kernel verification claimed. Check every identity, cluster decomposition, singularity bounds, branch selection, analytic transfer, and exact normalization against the original OEIS entries. Formalize the actual sequence definitions and asymptotic limits before claiming complete Lean proofs. Check novelty independently. No external submission. This is a bounded component contribution, not a publication-ready paper. Repository preflight, registry integration and combined build remain outstanding.
