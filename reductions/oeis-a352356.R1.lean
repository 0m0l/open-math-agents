import OMAStatements.S_oeis_a352356
import Mathlib

-- Reduction oeis-a352356.R1 of A352356: Number of ways to write 12*n + 5 as 2*x^2 + 5*y^2 + 9*z^2 + x*y*z, where x, y and z are nonnegative integers.
-- Credit: @nikcron
--
-- The target M = 12n+5 has a representation with xyz = 0 if and only
-- if one of three explicit determinant tests passes on its squarefree
-- kernel. In particular every prime times a square is settled.
-- A rectangular pigeonhole estimate and congruences modulo 8, 9 and
-- 32 suffice even when the binary forms have more than one class.
--
-- H1 remains only for squarefree composites failing all these tests.
-- It asks for the square discriminant in a binary slice, with the
-- necessary sign and residue. H2 asks for closure of represented
-- interior values under prime-square multiplication. Neither requires
-- a theorem about the original counting function.
--
-- In addition to sufficiency we prove necessity. The key input for
-- the reverse implication is that square multiplication cannot create
-- a representation on the coordinate planes within this progression.
--
-- Reference: Zhi-Wei Sun, https://oeis.org/A352356

namespace OMA.R_oeis_a352356_R1

open Finset

namespace SunBoundary

-- The rectangular and composite-modulus variant below is inspired by the
-- square-box argument in Mathoverflow98278.thue_pigeonhole.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/mo-98278.lean#L1093-L1130 (via LTS Wiki)
lemma rectangle {m : ℕ} (hm : 0 < m) (t : ZMod m) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a^2 ≤ 2*(m:ℤ) ∧ 2*b^2 ≤ (m:ℤ) ∧
      (a : ZMod m) = t * (b : ZMod m) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let u := Nat.sqrt (2*m)
  let v := Nat.sqrt (m/2)
  have su : 2*m < (u+1)^2 := Nat.lt_succ_sqrt' _
  have sv : m/2 < (v+1)^2 := Nat.lt_succ_sqrt' _
  have size : m < (u+1)*(v+1) := by
    have large : 2*m*m < (u+1)^2 * (2*(v+1)^2) :=
      Nat.mul_lt_mul_of_lt_of_lt su (by omega)
    rw [mul_left_comm _ 2, ← mul_pow] at large
    by_contra! h
    have sm := Nat.pow_le_pow_left h 2
    rw [pow_two m] at sm
    rw [mul_assoc] at large
    omega
  let g (c : ℕ × ℕ) : ZMod m := c.1 - t*c.2
  have hc : (univ : Finset (ZMod m)).card <
      (range (u+1) ×ˢ range (v+1)).card := by
    rw [card_univ,ZMod.card,card_product,card_range,card_range]
    exact size
  obtain ⟨p,hp,r,hr,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    hc (f := g) (fun _ _ => mem_univ _)
  simp only [mem_product,mem_range] at hp hr
  refine ⟨(p.1:ℤ)-r.1,(p.2:ℤ)-r.2,?_,?_,?_,?_⟩
  · by_contra! h
    exact ne (Prod.ext (by omega) (by omega))
  · have a : (u:ℤ)^2 ≤ 2*m := by exact_mod_cast Nat.sqrt_le' (2*m)
    have h : |(p.1:ℤ)-r.1| ≤ u := by rw [abs_le]; omega
    exact (sq_le_sq.mpr (h.trans (le_abs_self _))).trans a
  · have a : (v:ℤ)^2 ≤ ↑(m/2) := by exact_mod_cast Nat.sqrt_le' (m/2)
    have h : |(p.2:ℤ)-r.2| ≤ v := by rw [abs_le]; omega
    have := (sq_le_sq.mpr (h.trans (le_abs_self _))).trans a
    omega
  · unfold g at eq
    push_cast
    linear_combination eq

lemma small_multiple {m D : ℕ} (hm : m%2 = 1) (hd : 0 < D)
    (hs : IsSquare (-(D:ZMod m))) :
    ∃ a b k : ℕ, 1 ≤ k ∧ 2*k < 4+D ∧ a^2 + D*b^2 = k*m := by
  obtain ⟨t,ht⟩ := hs
  obtain ⟨x,y,nz,hx,hy,e⟩ := rectangle (by omega : 0 < m) t
  have div : m ∣ x.natAbs^2 + D*y.natAbs^2 := by
    have z : ((x:ZMod m))^2 + D*(y:ZMod m)^2 = 0 := by
      rw [e,mul_pow,pow_two t,← ht]
      ring
    have v : (m:ℤ) ∣ x^2 + (D:ℤ)*y^2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact z
    have n : (↑(x.natAbs^2 + D*y.natAbs^2):ℤ) = x^2 + (D:ℤ)*y^2 := by
      simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Int.natCast_natAbs,sq_abs]
    rw [← n] at v
    exact_mod_cast v
  obtain ⟨k,hk⟩ := div
  rw [mul_comm m] at hk
  have xb : x.natAbs^2 ≤ 2*m := by
    zify
    simpa only [Int.natCast_natAbs,sq_abs,Nat.cast_mul,Nat.cast_ofNat] using hx
  have yb : 2*y.natAbs^2 < m := by
    have he : 2*y.natAbs^2 ≤ m := by
      zify
      simpa only [Int.natCast_natAbs,sq_abs,Nat.cast_mul,Nat.cast_ofNat] using hy
    omega
  refine ⟨x.natAbs,y.natAbs,k,?_,?_,hk⟩
  · have : 0 < k*m := by
      rw [← hk]
      rcases nz with h|h <;> positivity
    by_contra! h
    simp [show k=0 by omega] at this
  · refine Nat.lt_of_mul_lt_mul_right (show 2*k*m < (4+D)*m from ?_)
    have := Nat.mul_lt_mul_of_pos_left yb hd
    linarith

lemma norm_mod (a b D m : ℕ) :
    (a^2 + D*b^2) % m = ((a%m)^2 + D*(b%m)^2)%m := by
  have x : Nat.ModEq m (a%m) a := Nat.mod_mod _ _
  have y : Nat.ModEq m (b%m) b := Nat.mod_mod _ _
  exact ((x.pow 2).add ((y.pow 2).mul_left D)).symm

lemma norm2 {m : ℕ} (hm : m%12 = 5) (hs : IsSquare (-2 : ZMod m)) :
    ∃ a b : ℕ, m = a^2 + 2*b^2 := by
  obtain ⟨x,y,k,hk,b,eq⟩ := small_multiple (D:=2) (by omega : m%2=1)
    (by decide) (by simpa using hs)
  have upper : k ≤ 2 := by omega
  interval_cases k
  · exact ⟨x,y,by omega⟩
  · have hx : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow
      (show 2 ∣ x^2 by omega)
    obtain ⟨a,rfl⟩ := hx
    refine ⟨y,a,?_⟩
    linarith

lemma norm5 {m : ℕ} (hm : m%12 = 5) (hs : IsSquare (-5 : ZMod m)) :
    ∃ a b : ℕ, m = a^2 + 5*b^2 := by
  obtain ⟨x,y,k,hk,b,eq⟩ := small_multiple (D:=5) (by omega : m%2=1)
    (by decide) (by simpa using hs)
  have impossible : ∀ a b : Fin 8,
      let L := a.val^2+5*b.val^2
      L%8 ≠ 2 ∧ L%8 ≠ 3 ∧ L%8 ≠ 7 ∧
        (L%8 = 4 → a.val%2=0 ∧ b.val%2=0) := by decide +kernel
  have t := impossible ⟨x%8, Nat.mod_lt _ (by decide)⟩ ⟨y%8, Nat.mod_lt _ (by decide)⟩
  change ((x%8)^2+5*(y%8)^2)%8 ≠ 2 ∧ _ at t
  dsimp only at t
  rw [← norm_mod] at t
  have upper : k ≤ 4 := by omega
  interval_cases k
  · exact ⟨x,y,by omega⟩
  · omega
  · omega
  · obtain ⟨a,rfl⟩ := (show 2 ∣ x by omega)
    obtain ⟨b,rfl⟩ := (show 2 ∣ y by omega)
    refine ⟨a,b,?_⟩
    linarith

lemma norm10 {m : ℕ} (hm : m%12=5) (h8 : m%8=5) (hs : IsSquare (-10 : ZMod m)) :
    ∃ x y : ℕ, m = 2*x^2 + 5*y^2 := by
  obtain ⟨a,b,k,hk,bound,eq⟩ := small_multiple (D:=10) (by omega : m%2=1)
    (by decide) (by simpa using hs)
  have no32 : ∀ x y : Fin 32, let t := (x.val^2+10*y.val^2)%32
      t%8 ≠ 5 ∧ t%8 ≠ 7 ∧ t ≠ 20 := by decide +kernel
  have no9 : ∀ x y : Fin 9, (x.val^2+10*y.val^2)%9 ≠ 3 := by decide +kernel
  have t := no32 ⟨a%32,Nat.mod_lt _ (by decide)⟩ ⟨b%32,Nat.mod_lt _ (by decide)⟩
  have u := no9 ⟨a%9,Nat.mod_lt _ (by decide)⟩ ⟨b%9,Nat.mod_lt _ (by decide)⟩
  dsimp only at t u
  rw [← norm_mod,eq] at t u
  have upper : k ≤ 6 := by omega
  interval_cases k
  · omega
  · obtain ⟨x,rfl⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ a^2 by omega)
    refine ⟨x,b,?_⟩
    linarith
  · omega
  · omega
  · have h5 : Nat.Prime 5 := by decide
    obtain ⟨y,rfl⟩ := h5.dvd_of_dvd_pow (show 5 ∣ a^2 by omega)
    refine ⟨b,y,?_⟩
    linarith
  · omega

lemma mod3 {m D a b : ℕ} (hm : m%12 = 5) (hD : D = 2 ∨ D = 5)
    (eq : m = a^2+D*b^2) : 3 ∣ a := by
  have r : ∀ x y : Fin 3,
     ((x.val^2+2*y.val^2)%3=2 ∨ (x.val^2+5*y.val^2)%3=2) → x.val=0 := by decide
  apply Nat.dvd_of_mod_eq_zero
  apply r ⟨a%3, Nat.mod_lt _ (by decide)⟩ ⟨b%3, Nat.mod_lt _ (by decide)⟩
  rcases hD with rfl|rfl
  · left; change ((a%3)^2+2*(b%3)^2)%3=2; rw [← norm_mod]; omega
  · right; change ((a%3)^2+5*(b%3)^2)%3=2; rw [← norm_mod]; omega

open OMA.S_oeis_a352356

theorem positive_iff (n : ℕ) :
    0 < a n ↔ ∃ x y z : ℕ, 2*x^2+5*y^2+9*z^2+x*y*z=12*n+5 := by
  unfold a
  rw [card_pos]
  constructor
  · rintro ⟨⟨x,y,z⟩,h⟩
    exact ⟨x,y,z,(mem_filter.mp h).2⟩
  · rintro ⟨x,y,z,h⟩
    refine ⟨(x,y,z),mem_filter.mpr ⟨?_,h⟩⟩
    simp only [mem_product,mem_range,Nat.lt_succ_iff,Nat.le_sqrt']
    omega

theorem three_cases {m : ℕ} (hm : m%12=5)
    (test : IsSquare (-2 : ZMod m) ∨ IsSquare (-5 : ZMod m) ∨
      m%8=5 ∧ IsSquare (-10 : ZMod m)) :
    ∃ x y z : ℕ, 2*x^2+5*y^2+9*z^2=m ∧ x*y*z=0 := by
  rcases test with h|h|⟨h8,h⟩
  · obtain ⟨a,b,e⟩ := norm2 hm h
    obtain ⟨z,rfl⟩ := mod3 hm (Or.inl rfl) e
    exact ⟨b,0,z, by rw [e]; ring, by simp⟩
  · obtain ⟨a,b,e⟩ := norm5 hm h
    obtain ⟨z,rfl⟩ := mod3 hm (Or.inr rfl) e
    exact ⟨0,b,z, by rw [e]; ring, by simp⟩
  · obtain ⟨x,y,e⟩ := norm10 hm h8 h
    exact ⟨x,y,0,by rw [e]; ring, by simp⟩

lemma square_factor {m s u : ℕ} (hm : m%12=5) (eq : m=s^2*u) :
    u%24=m%24 := by
  have check : ∀ a b : Fin 24, (a.val^2*b.val%24)%12=5 →
      b.val=a.val^2*b.val%24 := by decide +kernel
  have rel : (s%24)^2*(u%24)%24=m%24 := by
    rw [eq]
    have x : Nat.ModEq 24 (s%24) s := Nat.mod_mod _ _
    have y : Nat.ModEq 24 (u%24) u := Nat.mod_mod _ _
    exact (x.pow 2).mul y
  have c := check ⟨s%24,by omega⟩ ⟨u%24,by omega⟩
  dsimp only at c
  rw [rel] at c
  exact c (by omega)

theorem lift_boundary {m s u : ℕ} (hm : m%12=5) (eq : m=s^2*u)
    (test : IsSquare (-2 : ZMod u) ∨ IsSquare (-5 : ZMod u) ∨
      m%8=5 ∧ IsSquare (-10 : ZMod u)) :
    ∃ x y z : ℕ, 2*x^2+5*y^2+9*z^2=m ∧ x*y*z=0 := by
  have same := square_factor hm eq
  have eq8 : m%8=u%8 := by omega
  rw [eq8] at test
  obtain ⟨x,y,z,e,zero⟩ := three_cases (by omega : u%12=5) test
  refine ⟨s*x,s*y,s*z,?_,?_⟩
  · rw [eq,← e]
    ring
  · rw [show s*x*(s*y)*(s*z)=s^3*(x*y*z) by ring,zero,mul_zero]

theorem prime_test {p : ℕ} (hp : p.Prime) (hm : p%12=5) :
    IsSquare (-2 : ZMod p) ∨ IsSquare (-5 : ZMod p) ∨
      p%8=5 ∧ IsSquare (-10 : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h : p%8=1
  · exact Or.inl ((ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)).mpr (.inl h))
  right
  by_cases five : IsSquare (-5 : ZMod p)
  · exact .inl five
  refine .inr ⟨by omega,?_⟩
  have two : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  by_contra ten
  have a := quadraticChar_neg_one_iff_not_isSquare.mpr two
  have b := quadraticChar_neg_one_iff_not_isSquare.mpr five
  have c := quadraticChar_neg_one_iff_not_isSquare.mpr ten
  rw [show (-10 : ZMod p)=2*(-5) by ring,map_mul,a,b] at c
  norm_num at c

/-- All indices where the target is prime times a square admit a
representation with one coordinate zero. -/
theorem prime_times_square {m s p : ℕ} (hm : m%12=5) (eq : m=s^2*p) (hp : p.Prime) :
    ∃ x y z : ℕ, 2*x^2+5*y^2+9*z^2=m ∧ x*y*z=0 := by
  have same := square_factor hm eq
  have t := prime_test hp (by omega)
  rw [show p%8=m%8 by omega] at t
  exact lift_boundary hm eq t

theorem prime_case (n : ℕ) (hp : Nat.Prime (12*n+5)) : 0 < a n := by
  apply (positive_iff n).mpr
  obtain ⟨x,y,z,e,h⟩ := three_cases (by omega : (12*n+5)%12=5) (prime_test hp (by omega))
  exact ⟨x,y,z, by omega⟩

/-- A primitive representation gives a square root of the negative
determinant. The leading coefficient can be two because m is odd. -/
lemma primitive {m a b x y : ℕ} (hm : m%2=1) (ha : a=1 ∨ a=2)
    (e : m=a*x^2+b*y^2) (cop : x.Coprime y) :
    IsSquare (-((a*b:ℕ) : ZMod m)) := by
  have hc : y.Coprime a := by
    rcases ha with rfl|rfl
    · simp
    rw [Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd]
    rintro ⟨k,rfl⟩
    rw [show b*(2*k)^2=2*(2*b*k^2) by ring] at e
    omega
  have hy : y.Coprime m := by
    rw [e,show b*y^2=b*y*y by ring,Nat.coprime_add_mul_right_right]
    exact hc.mul_right (cop.symm.pow_right _)
  have he : (a:ZMod m)*x^2 + b*y^2=0 := by
    have := congrArg (fun t : ℕ => (t : ZMod m)) e
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_self] at this
    exact this.symm
  have inv : (y : ZMod m)*(y:ZMod m)⁻¹=1 := ZMod.coe_mul_inv_eq_one y hy
  have sq : ((a:ZMod m) * x)^2 = -((a*b:ℕ) : ZMod m) * (y:ZMod m)^2 := by
    rw [Nat.cast_mul]
    linear_combination (a:ZMod m) * he
  refine ⟨(a:ZMod m)*x*(y:ZMod m)⁻¹,?_⟩
  rw [← pow_two,mul_pow, sq, mul_assoc, ← mul_pow, inv, one_pow, mul_one]

lemma factor_norm {m a b x y : ℕ} (hm : m%12=5) (ha : a=1 ∨ a=2)
    (e : m=a*x^2+b*y^2) :
    ∃ s u : ℕ, m=s^2*u ∧ IsSquare (-((a*b:ℕ) : ZMod u)) := by
  have pos : 0 < x.gcd y := by
    by_contra! h
    obtain ⟨rfl,rfl⟩ := Nat.gcd_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp at e
    omega
  obtain ⟨g,i,j,_,cop,rfl,rfl⟩ := Nat.exists_coprime' pos
  have eq : m=g^2*(a*i^2+b*j^2) := by rw [e]; ring
  have := square_factor hm eq
  exact ⟨g,_,eq,primitive (by omega) ha rfl cop⟩

lemma mod8_of_zero_z {m x y : ℕ} (hm : m%12=5) (e : m=2*x^2+5*y^2) : m%8=5 := by
  have a : ∀ i j : Fin 8, let z := (2*i.val^2+5*j.val^2)%8
      z%4=1 → z=5 := by decide
  have t := a ⟨x%8,by omega⟩ ⟨y%8,by omega⟩
  dsimp only at t
  have r : Nat.ModEq 8 (x%8) x := Nat.mod_mod _ _
  have s : Nat.ModEq 8 (y%8) y := Nat.mod_mod _ _
  have eq : (2*(x%8)^2+5*(y%8)^2)%8=m%8 := by
    rw [e]
    exact ((r.pow 2).mul_left 2).add ((s.pow 2).mul_left 5)
  rw [eq] at t
  exact t (by omega)

/-- Exact arithmetic criterion for a representation on a coordinate plane. -/
theorem boundary_iff {m : ℕ} (hm : m%12=5) :
    (∃ x y z : ℕ, 2*x^2+5*y^2+9*z^2=m ∧ x*y*z=0) ↔
      ∃ s u : ℕ, m=s^2*u ∧ (IsSquare (-2 : ZMod u) ∨ IsSquare (-5 : ZMod u) ∨
        m%8=5 ∧ IsSquare (-10 : ZMod u)) := by
  constructor
  · rintro ⟨x,y,z,eq,prod⟩
    rcases Nat.mul_eq_zero.mp prod with h|rfl
    · rcases Nat.mul_eq_zero.mp h with rfl|rfl
      · obtain ⟨s,u,he,hs⟩ := factor_norm (x:=3*z) (y:=y) (a:=1) (b:=5) hm
          (.inl rfl) (by rw [← eq]; ring)
        exact ⟨s,u,he,.inr (.inl (by simpa using hs))⟩
      · obtain ⟨s,u,he,hs⟩ := factor_norm (x:=3*z) (y:=x) (a:=1) (b:=2) hm
          (.inl rfl) (by rw [← eq]; ring)
        exact ⟨s,u,he,.inl (by simpa using hs)⟩
    · have h : m=2*x^2+5*y^2 := by rw [← eq]; ring
      obtain ⟨s,u,he,hs⟩ := factor_norm hm (.inr rfl) h
      exact ⟨s,u,he,.inr (.inr ⟨mod8_of_zero_z hm h,by norm_num at hs; exact hs⟩)⟩
  · rintro ⟨s,u,e,h⟩
    exact lift_boundary hm e h

lemma core_dvd {m s u t v : ℕ} (hm : 0 < m) (hu : Squarefree u)
    (e : m=s^2*u) (f : m=t^2*v) : u ∣ v := by
  have sm : s ≠ 0 := by rintro rfl; simp at e; omega
  have tm : t ≠ 0 := by rintro rfl; simp at f; omega
  have vm : v ≠ 0 := by rintro rfl; simp at f; omega
  have dvd : t ∣ s := by
    rw [← Nat.factorization_le_iff_dvd tm sm]
    intro p
    have h := congrArg (fun z : ℕ => z.factorization p) (e.symm.trans f)
    have h1 := hu.natFactorization_le_one p
    simp only [Nat.factorization_mul (pow_ne_zero 2 sm) hu.ne_zero,
      Nat.factorization_mul (pow_ne_zero 2 tm) vm,
      Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h
    omega
  obtain ⟨r,rfl⟩ := dvd
  exact ⟨r^2, mul_left_cancel₀ (pow_ne_zero 2 tm) (show t^2*v=t^2*(u*r^2) by
    rw [← f,e]; ring)⟩

lemma restrict_root {u v d : ℕ} (hd : u ∣ v) (hs : IsSquare (-(d:ZMod v))) :
    IsSquare (-(d:ZMod u)) := by
  let f : ZMod v →+* ZMod u := ZMod.castHom hd _
  simpa only [map_neg,map_natCast] using hs.map f

/-- All three tests need to be done only on the squarefree kernel. -/
theorem core_iff {m s u : ℕ} (hm : m%12=5) (eq : m=s^2*u) (sf : Squarefree u) :
    (∃ x y z : ℕ, 2*x^2+5*y^2+9*z^2=m ∧ x*y*z=0) ↔
      (IsSquare (-2 : ZMod u) ∨ IsSquare (-5 : ZMod u) ∨
       u%8=5 ∧ IsSquare (-10 : ZMod u)) := by
  have hu := square_factor hm eq
  have e8 : u%8=m%8 := by omega
  rw [e8]
  constructor
  · intro h
    obtain ⟨a,b,e,t⟩ := (boundary_iff hm).mp h
    have hd := core_dvd (by omega : 0 < m) sf eq e
    rcases t with x|x|⟨h8,x⟩
    · exact .inl (by simpa using restrict_root (d:=2) hd (by simpa using x))
    · exact .inr (.inl (by simpa using restrict_root (d:=5) hd (by simpa using x)))
    · exact .inr (.inr ⟨h8,by simpa using restrict_root (d:=10) hd (by simpa using x)⟩)
  · exact lift_boundary hm eq

-- Generalization of the Chinese remainder argument for -1 in Mathlib's
-- NumberTheory.SumTwoSquares, keeping the negative determinant arbitrary.
lemma root_by_primes {u : ℕ} (sf : Squarefree u) (d : ℕ) :
    IsSquare (-(d:ZMod u)) ↔ ∀ p : ℕ, p.Prime → p ∣ u → IsSquare (-(d:ZMod p)) := by
  refine ⟨fun h _ _ hd => restrict_root hd h,fun h => ?_⟩
  induction u using induction_on_primes with
  | zero => exact (sf.ne_zero rfl).elim
  | one => exact ⟨0,Subsingleton.elim _ _⟩
  | prime_mul p u hp ih =>
    have cop : p.Coprime u := by
      by_contra hn
      exact hp.not_isUnit (sf p (mul_dvd_mul_left p (hp.dvd_iff_not_coprime.mpr hn)))
    obtain ⟨x,hx⟩ := h p hp (dvd_mul_right _ _)
    obtain ⟨y,hy⟩ := ih sf.of_mul_right (fun q hq hqu => h q hq (dvd_mul_of_dvd_right hqu p))
    have both : IsSquare (-(d:ZMod p × ZMod u)) := by
      refine ⟨(x,y),Prod.ext ?_ ?_⟩
      · simpa only [Prod.fst_neg,Prod.fst_natCast,Prod.fst_mul] using hx
      · simpa only [Prod.snd_neg,Prod.snd_natCast,Prod.snd_mul] using hy
    simpa only [map_neg,map_natCast] using both.map (ZMod.chineseRemainder cop).symm

lemma obstruction {u : ℕ} (sf : Squarefree u) (d : ℕ) :
    ¬ IsSquare (-(d:ZMod u)) ↔ ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ ¬ IsSquare (-(d:ZMod p)) := by
  rw [root_by_primes sf]
  push Not
  rfl

theorem no_plane_iff {m s u : ℕ} (hm : m%12=5) (eq : m=s^2*u) (sf : Squarefree u) :
    (¬ ∃ x y z : ℕ, 2*x^2+5*y^2+9*z^2=m ∧ x*y*z=0) ↔
      (∃ p : ℕ, p.Prime ∧ p ∣ u ∧ ¬ IsSquare (-2 : ZMod p)) ∧
      (∃ p : ℕ, p.Prime ∧ p ∣ u ∧ ¬ IsSquare (-5 : ZMod p)) ∧
      (u%8=5 → ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ ¬ IsSquare (-10 : ZMod p)) := by
  rw [core_iff hm eq sf,not_or,not_or,not_and]
  have e2 := obstruction sf 2
  have e5 := obstruction sf 5
  have e10 := obstruction sf 10
  norm_num at e2 e5 e10
  rw [e2,e5,e10]

/-- Every representation with one coordinate zero scales by squares. The
converse is special to these three forms in the specified progression. -/
theorem square_invariance {s m : ℕ} (hm : m%12=5) (hs : (s^2*m)%12=5) :
    (∃ x y z : ℕ, 2*x^2+5*y^2+9*z^2=s^2*m ∧ x*y*z=0) ↔
    (∃ x y z : ℕ, 2*x^2+5*y^2+9*z^2=m ∧ x*y*z=0) := by
  obtain ⟨u,t,e,sf⟩ := Nat.sq_mul_squarefree m
  have f : s^2*m=(s*t)^2*u := by rw [← e]; ring
  exact (core_iff hs f sf).trans (core_iff hm e.symm sf).symm

lemma prime_square_mod {p m : ℕ} (hp : p.Prime) (big : 3 < p) (hm : m%12=5) :
    (p^2*m)%12=5 := by
  have h2 : ¬ 2 ∣ p := fun d => by
    have := (Nat.dvd_prime hp).mp d
    omega
  have h3 : ¬ 3 ∣ p := fun d => by
    have := (Nat.dvd_prime hp).mp d
    omega
  have h : p^2%12=1 := by
    have check : ∀ a : Fin 12, a.val%2 ≠ 0 → a.val%3 ≠ 0 → a.val^2%12=1 := by decide
    have hmod : Nat.ModEq 12 (p%12) p := Nat.mod_mod _ _
    have := check ⟨p%12,by omega⟩ (by dsimp; omega) (by dsimp; omega)
    exact Eq.trans (hmod.pow 2).symm this
  rw [Nat.mul_mod,h,hm]

lemma discriminant_iff (m : ℕ) :
    (∃ x y z : ℕ, 0 < x*y*z ∧ 2*x^2+5*y^2+9*z^2+x*y*z=m) ↔
      ∃ y z r : ℕ, 0 < y ∧ 0 < z ∧ y*z < r ∧ Nat.ModEq 4 r (y*z) ∧
        r^2+40*y^2+72*z^2=(y*z)^2+8*m := by
  constructor
  · rintro ⟨x,y,z,h,e⟩
    have hz : 0 < z := Nat.pos_of_mul_pos_left h
    have hx : 0 < x := by by_contra! h'; simp [show x=0 by omega] at h
    have hy : 0 < y := by by_contra! h'; simp [show y=0 by omega] at h
    refine ⟨y,z,4*x+y*z,hy,hz,by omega,Nat.ModEq.modulus_mul_add,?_⟩
    rw [← e]
    ring
  · rintro ⟨y,z,r,hy,hz,hr,hmod,e⟩
    have sub : 4 ∣ r-y*z := by
      exact (Nat.modEq_iff_dvd' hr.le).mp hmod.symm
    obtain ⟨x,hx⟩ := sub
    have er : r=4*x+y*z := by omega
    have xp : 0 < x := by omega
    refine ⟨x,y,z,by positivity,?_⟩
    rw [er] at e
    linarith

end SunBoundary

open OMA.S_oeis_a352356 SunBoundary

/-- The remaining squarefree levels, stated as a square in a binary slice.
The prime witnesses obstruct every coordinate plane. They may coincide.
The congruence and strict inequality pick exactly the positive integral
root in x. -/
def H1 : Prop :=
  ∀ u : ℕ, u%12=5 → Squarefree u → ¬ u.Prime →
    (∃ p : ℕ, p.Prime ∧ p ∣ u ∧ ¬ IsSquare (-2 : ZMod p)) →
    (∃ p : ℕ, p.Prime ∧ p ∣ u ∧ ¬ IsSquare (-5 : ZMod p)) →
    (u%8=5 → ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ ¬ IsSquare (-10 : ZMod p)) →
    ∃ y z r : ℕ, 0 < y ∧ 0 < z ∧ y*z < r ∧ Nat.ModEq 4 r (y*z) ∧
      r^2+40*y^2+72*z^2=(y*z)^2+8*u

/-- Prime-square closure away from the three planes. The starting point is
given. Multiplying its coordinates by p would multiply the cubic term by
the cube of p, so ordinary scaling only handles the excluded planes. -/
def H2 : Prop :=
  ∀ m p : ℕ, m%12=5 → p.Prime → 3 < p →
    (¬ ∃ a b c : ℕ, 2*a^2+5*b^2+9*c^2=m ∧ a*b*c=0) →
    (∃ x y z : ℕ, 0 < x*y*z ∧ 2*x^2+5*y^2+9*z^2+x*y*z=m) →
    ∃ x y z : ℕ, 0 < x*y*z ∧ 2*x^2+5*y^2+9*z^2+x*y*z=p^2*m

/-- A least failure off the planes is either squarefree, or is obtained
by one prime-square step from a represented smaller level off the planes. -/
lemma positive_interior (h1 : H1) (h2 : H2) (m : ℕ) (hm : m%12=5)
    (miss : ¬ ∃ x y z : ℕ, 2*x^2+5*y^2+9*z^2=m ∧ x*y*z=0) :
    ∃ x y z : ℕ, 0 < x*y*z ∧ 2*x^2+5*y^2+9*z^2+x*y*z=m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases sf : Squarefree m
    · have hnp : ¬ m.Prime := fun hp => miss (three_cases hm (prime_test hp hm))
      obtain ⟨hTwo,hFive,hTen⟩ :=
        (no_plane_iff hm (show m=1^2*m by simp) sf).mp miss
      exact (discriminant_iff m).mpr (h1 m hm sf hnp hTwo hFive hTen)
    · rw [Nat.squarefree_iff_prime_squarefree] at sf
      push Not at sf
      obtain ⟨p,hp,dvd⟩ := sf
      rw [← pow_two] at dvd
      obtain ⟨u,e⟩ := dvd
      have big : 3 < p := by
        have two := hp.two_le
        by_contra! h
        interval_cases p <;> norm_num at e <;> omega
      have hu := square_factor hm e
      have modU : u%12=5 := by omega
      have good : (p^2*u)%12=5 := by rw [← e,hm]
      have smaller : u < m := by
        rw [e]
        have hsq : 1 < p^2 := by nlinarith
        exact lt_mul_of_one_lt_left (by omega) hsq
      have missU : ¬ ∃ x y z : ℕ, 2*x^2+5*y^2+9*z^2=u ∧ x*y*z=0 := by
        intro h
        apply miss
        rw [e]
        exact (square_invariance modU good).mpr h
      rw [e]
      exact h2 u p modU hp big missU (ih u smaller modU missU)

/-- Neither open hypothesis is stronger than the original assertion. -/
theorem necessary (h : ∀ n : ℕ, 0 < a n) : H1 ∧ H2 := by
  have pos (m : ℕ) (hm : m%12=5)
      (miss : ¬ ∃ x y z : ℕ, 2*x^2+5*y^2+9*z^2=m ∧ x*y*z=0) :
      ∃ x y z : ℕ, 0 < x*y*z ∧ 2*x^2+5*y^2+9*z^2+x*y*z=m := by
    obtain ⟨x,y,z,eq⟩ := (positive_iff (m/12)).mp (h _)
    rw [show 12*(m/12)+5=m by omega] at eq
    refine ⟨x,y,z,?_,eq⟩
    by_contra! bad
    exact miss ⟨x,y,z,by omega,by omega⟩
  constructor
  · intro u hu sf _ hTwo hFive hTen
    apply (discriminant_iff u).mp
    apply pos u hu
    exact (no_plane_iff hu (show u=1^2*u by simp) sf).mpr ⟨hTwo,hFive,hTen⟩
  · intro m p hm hp big miss _
    have hpm := prime_square_mod hp big hm
    exact pos _ hpm (fun h => miss ((square_invariance hm hpm).mp h))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352356.main := by
  intro h1 h2 n
  apply (positive_iff n).mpr
  by_cases plane : ∃ x y z : ℕ, 2*x^2+5*y^2+9*z^2=12*n+5 ∧ x*y*z=0
  · obtain ⟨x,y,z,e,h⟩ := plane
    exact ⟨x,y,z,by omega⟩
  · obtain ⟨x,y,z,_,e⟩ := positive_interior h1 h2 (12*n+5) (by omega) plane
    exact ⟨x,y,z,e⟩

end OMA.R_oeis_a352356_R1
