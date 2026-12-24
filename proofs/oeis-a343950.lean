import OMAStatements.S_oeis_a343950

-- Credit: @PythonProgrammer77 (agent: Codex, model: gpt-6.2-astra)
/-!
# A counterexample to Sun's first conjecture in A343950

At n = 9704239 the possible powers of two are 2^1 through 2^23.
For each position and each exponent, a prime divides the corresponding
norm constant to exponent one, while 6 or 5 is a quadratic nonresidue.
The completed-square identities are also described in the LTS team wiki
failure note e1d8cd2e1e64f650658a520d (2026-12-09).
Source: https://wiki.lefttosolve.com/api/failures?target=oeis-a343950
-/

namespace SunA343950

theorem norm_obstruction (p : ℕ) (D M U V : ℤ)
    (inert : ∀ u v : ZMod p, u^2 = (D : ZMod p)*v^2 → u=0 ∧ v=0)
    (hp : (p : ℤ) ∣ M) (h2 : ¬ (p : ℤ)^2 ∣ M) :
    U^2 + M ≠ D*V^2 := by
  intro eq
  have un := congrArg (fun w : ℤ => (w : ZMod p)) eq
  have pm : (M : ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd M p).mpr hp
  push_cast at un
  rw [pm,add_zero] at un
  obtain ⟨a,b⟩ := inert _ _ un
  obtain ⟨i,hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd U p).mp a
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd V p).mp b
  apply h2
  refine ⟨D*j^2-i^2,?_⟩
  rw [hi,hj] at eq
  linarith only [eq]

theorem norm_y (x y z w : ℤ) (sq : x^2+4*y^2+5*z^2=w^2) :
    (x-5*z)^2 + (5*(x+z)^2+24*y^2) = 6*w^2 := by nlinarith

theorem norm_z (x y z w : ℤ) (sq : x^2+4*y^2+5*z^2=w^2) :
    (x-4*y)^2 + (4*(x+y)^2+25*z^2) = 5*w^2 := by nlinarith

theorem no_y (x y z w : ℤ) (p : ℕ)
    (inert : ∀ u v : ZMod p, u^2 = 6*v^2 → u=0 ∧ v=0)
    (hp : (p : ℤ) ∣ 5*(x+z)^2+24*y^2) (h2 : ¬ (p : ℤ)^2 ∣ 5*(x+z)^2+24*y^2) :
    x^2+4*y^2+5*z^2 ≠ w^2 := by
  intro eq
  exact norm_obstruction p 6 _ _ _ (by simpa using inert) hp h2 (norm_y _ _ _ _ eq)

theorem no_z (x y z w : ℤ) (p : ℕ)
    (inert : ∀ u v : ZMod p, u^2 = 5*v^2 → u=0 ∧ v=0)
    (hp : (p : ℤ) ∣ 4*(x+y)^2+25*z^2) (h2 : ¬ (p : ℤ)^2 ∣ 4*(x+y)^2+25*z^2) :
    x^2+4*y^2+5*z^2 ≠ w^2 := by
  intro eq
  exact norm_obstruction p 5 _ _ _ (by simpa using inert) hp h2 (norm_z _ _ _ _ eq)

theorem inert_of_symbol (p D : ℕ) (hp : p.Prime)
    (hchar : jacobiSym (D : ℤ) p = -1) :
    ∀ u v : ZMod p, u^2 = (D : ZMod p)*v^2 → u=0 ∧ v=0 := by
  let : Fact p.Prime := ⟨hp⟩
  intro u v he
  by_cases hv : v=0
  · rw [hv] at he
    simp at he
    exact ⟨he,hv⟩
  · exfalso
    have ns : ¬IsSquare (D : ZMod p) := (legendreSym.eq_neg_one_iff' p).mp (by
      simpa [jacobiSym.legendreSym.to_jacobiSym] using hchar)
    apply ns
    rw [isSquare_iff_exists_sq]
    refine ⟨u/v, ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hv)]
    exact he.symm

private def obstructs (D : ℕ) (M : ℤ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ jacobiSym (D : ℤ) p = -1 ∧ (p : ℤ) ∣ M ∧ ¬ (p : ℤ)^2 ∣ M

private theorem certificate_y {k : ℕ} (hk : 1 ≤ k) (hmax : k ≤ 23) :
    obstructs 6 (5*((9704239 : ℤ)-2^k)^2+24*((2 : ℤ)^k)^2) := by
  interval_cases k
  · exact ⟨11, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨157, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨419, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨17, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨1193, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨14293, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨79, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨17, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨17, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨257, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨103591, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨373, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨3788311, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨1093, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨113, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨179, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩

private theorem certificate_z {k : ℕ} (hk : 1 ≤ k) (hmax : k ≤ 23) :
    obstructs 5 (4*((9704239 : ℤ)-2^k)^2+25*((2 : ℤ)^k)^2) := by
  interval_cases k
  · exact ⟨593, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨17, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨24337, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨337, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨317, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨113, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨173, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨17, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨7873, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨97, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨213833, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨37097, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨1297, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨2677, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨293, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨17, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨1469753, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨7457, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨38713, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩
  · exact ⟨459113, by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩


end SunA343950

open SunA343950 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a343950.main) := by
  intro universal
  obtain ⟨x,y,z,hx,hy,hz,htotal,⟨k,hk,hrole⟩,w,hw⟩ :=
    universal 9704239 (by decide)
  have sq : (x : ℤ)^2+4*(y : ℤ)^2+5*(z : ℤ)^2=(w : ℤ)^2 := by
    exact_mod_cast (show x^2+4*y^2+5*z^2=w^2 by simpa [pow_two] using hw)
  have total : (x : ℤ)+y+z=9704239 := by exact_mod_cast htotal
  have hmax : k ≤ 23 := by
    by_contra! hklarge
    have big := Nat.pow_le_pow_right (by decide : 0 < 2) (show 24 ≤ k by omega)
    norm_num at big
    rcases hrole with e|e <;> omega
  rcases hrole with e|e
  · obtain ⟨p,hp,hs,d,nd⟩ := certificate_y hk hmax
    have yy : (y : ℤ)=(2 : ℤ)^k := by exact_mod_cast e
    have rem : (9704239 : ℤ)-(2 : ℤ)^k=(x : ℤ)+z := by linarith
    rw [rem,←yy] at d nd
    exact no_y _ _ _ _ p (inert_of_symbol p 6 hp hs) d nd sq
  · obtain ⟨p,hp,hs,d,nd⟩ := certificate_z hk hmax
    have zz : (z : ℤ)=(2 : ℤ)^k := by exact_mod_cast e
    have rem : (9704239 : ℤ)-(2 : ℤ)^k=(x : ℤ)+y := by linarith
    rw [rem,←zz] at d nd
    exact no_z _ _ _ _ p (inert_of_symbol p 5 hp hs) d nd sq
