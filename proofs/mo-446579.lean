import OMAStatements.S_mo_446579

/-!
Source: https://mathoverflow.net/questions/446579
Credit: @Cameron-Lyons (Codex)

Take a=2^i, b=2^(2r-i) for 0≤i≤r. The common positive-degree Hilbert
function of the tricanonical products is ab(6n-1)². Their Albanese
dimensions a+b+2 decrease strictly. On the fixed elliptic product we
distinguish the types by divisibility of the alternating form.

For duality we apply the alternating form as a complex linear map
to the period plane. Integral markings act on its image by the
contragredient. Applying the dual construction twice is scalar, and
local analytic frames transform linearly. This gives both the map
on orbits and its categorical descent under the specified hypotheses.
-/

namespace OMA.S_mo_446579
noncomputable section
open Set Module Filter
open scoped Classical ComplexConjugate Topology
open CategoryTheory

variable {g : ℕ}

theorem nonsingular (a : ℕ) : smoothCharts a := by
  intro b x y h
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by
      intro hx
      cases b <;> simp [chart, hy, hx] at h
    right
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hx)
  · exact Or.inl (mul_ne_zero (by norm_num) hy)

theorem separates_three {a : ℕ} (ha : 0 < a) : separates a := by
  let i : Fin (3*a+1) := ⟨1, by omega⟩
  let j : Fin (3*a+1-(a+2)) := ⟨0, by omega⟩
  constructor
  · intro x y z w h
    exact ⟨by simpa [sections, i] using congrFun h (.inl i),
      by simpa [sections, j] using congrFun h (.inr j)⟩
  · intro x y u v h
    exact ⟨by simpa [jets, i] using congrFun h (.inl i),
      by simpa [jets, j] using congrFun h (.inr j)⟩

theorem mono_count {a : ℕ} (ha : 0 < a) (n : ℕ) :
    Fintype.card (monomials a (3*a*(n+1))) = a * (6*n+5) := by
  simp only [monomials, Fintype.card_sum, Fintype.card_fin]
  rw [mul_add, mul_one, show a * (6*n + 5) = 3*a*n + 3*a*n + 5*a by ring]
  omega

theorem q_eq (p : ℕ × ℕ) : albDim p = p.1 + p.2 + 2 := by
  simp only [albDim, monomials, Fintype.card_sum, Fintype.card_fin]
  omega

def examplePair (r : ℕ) (i : Fin (r+1)) : ℕ × ℕ :=
  (2^i.val, 2^(2*r-i.val))

theorem exampleOK (r : ℕ) (i : Fin (r+1)) : productOK (examplePair r i) := by
  intro a ha
  have hp : 0 < a := by
    simp [examplePair] at ha
    rcases ha with rfl | rfl <;> positivity
  exact ⟨hp, nonsingular a, separates_three hp⟩

theorem same_product (r : ℕ) (i : Fin (r+1)) :
    (examplePair r i).1 * (examplePair r i).2 = 2^(2*r) := by
  simp only [examplePair, ← pow_add, Nat.add_sub_of_le (show i.val ≤ 2*r by omega)]

theorem count_formula (r : ℕ) (i : Fin (r+1)) (n : ℕ) :
    hilbert (examplePair r i) n =
      if n = 0 then 1 else 2^(2*r) * (6*n-1)^2 := by
  cases n with
  | zero => simp [hilbert, monomials]
  | succ m =>
    obtain ⟨a, b, ha, hb, hp⟩ : ∃ a b, 0 < a ∧ 0 < b ∧ examplePair r i = (a,b) :=
      ⟨2^i.val, 2^(2*r-i.val), by positivity, by positivity, rfl⟩
    have hab := same_product r i
    rw [hp] at hab ⊢
    simp only [hilbert, Fintype.card_prod, mono_count ha, mono_count hb, Nat.succ_ne_zero,
      if_false, show 6*(m+1)-1 = 6*m+5 by omega]
    change a * b = _ at hab
    rw [← hab]
    ring

theorem strict_q (r : ℕ) : StrictAnti (fun i : Fin (r+1) => albDim (examplePair r i)) := by
  intro i j hij
  have lt : (examplePair r i).1 < (examplePair r j).1 :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) hij
  have le : (examplePair r j).1 ≤ (examplePair r j).2 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show j.val ≤ 2*r-j.val by omega)
  have h := (same_product r i).trans (same_product r j).symm
  have h' := mul_lt_mul_of_pos_left (lt.trans_le le) (Nat.sub_pos_of_lt lt)
  rw [Nat.sub_mul, Nat.sub_mul] at h'
  have hsum : (examplePair r i).1 * ((examplePair r j).1 + (examplePair r j).2) <
      (examplePair r i).1 * ((examplePair r i).1 + (examplePair r i).2) := by
    rw [mul_add, mul_add, h, mul_comm (examplePair r i).1 (examplePair r j).1]
    omega
  simp only [q_eq]
  exact Nat.add_lt_add_right (Nat.lt_of_mul_lt_mul_left hsum) _

variable {d e : Fin g → ℕ} {m : ℕ}

def rotate (d : Fin g → ℕ) : Space g →ₗ[ℂ] Space g where
  toFun x i := (-(d i : ℂ) * (x i).2, (d i : ℂ) * (x i).1)
  map_add' x y := by ext i <;> simp [mul_add]
  map_smul' a x := by ext i <;> simp <;> ring

theorem rotate_pairing (d : Fin g → ℕ) (x y : Space g) :
    pairing (rotate d x) y = pol d x y := by
  unfold pairing pol
  apply Finset.sum_congr rfl
  intro i _
  simp [rotate]
  ring

theorem rotate_bar (d : Fin g → ℕ) (x : Space g) : bar (rotate d x) = rotate d (bar x) := by
  ext i <;> simp [bar, rotate]

theorem rotate_twice (h : ∀ i, d i * e i = m) (x : Space g) :
    rotate e (rotate d x) = -(m : ℂ) • x := by
  ext i
  · simp [rotate, ← h i]
    ring
  · simp [rotate, ← h i]
    ring

theorem rotate_pol (h : ∀ i, d i * e i = m) (x y : Space g) :
    pol e (rotate d x) (rotate d y) = (m : ℂ) * pol d x y := by
  unfold pol
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [rotate, ← h i]
  ring

theorem rotate_bijective (hm : 0 < m) (h : ∀ i, d i * e i = m) :
    Function.Bijective (rotate d) := by
  have hi : Function.Injective (rotate d) := by
    intro x y he
    have hz : -(m : ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')
    exact smul_right_injective _ hz (by simp only [← rotate_twice h, he])
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

theorem rotate_mem (hm : 0 < m) (h : ∀ i, d i * e i = m)
    (P : Submodule ℂ (Space g)) (x : Space g) :
    rotate d x ∈ P.map (rotate d) ↔ x ∈ P := by
  constructor
  · rintro ⟨z, hz, he⟩
    rwa [← (rotate_bijective hm h).1 he]
  · exact fun hx => ⟨x, hx, rfl⟩

theorem dual_period (hm : 0 < m) (h : ∀ i, d i * e i = m) (P : Marked d) :
    riemann e (P.val.map (rotate d)) := by
  have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  constructor
  · intro l
    obtain ⟨x, rfl⟩ := (rotate_bijective hm h).2 l
    rw [rotate_mem hm h, P.property.1 x]
    constructor
    · rintro hx _ ⟨y, hy, rfl⟩
      rw [rotate_pol h, hx y hy, mul_zero]
    · intro hx y hy
      have ht := hx _ ⟨y, hy, rfl⟩
      rw [rotate_pol h] at ht
      exact (mul_eq_zero.mp ht).resolve_left hn
  · rintro _ ⟨x, hx, rfl⟩ hn'
    have hx' : x ≠ 0 := fun he => hn' (by rw [he, map_zero])
    rw [rotate_bar, rotate_pol h, Complex.mul_im, Complex.natCast_im, Complex.natCast_re,
      zero_mul, add_zero]
    exact mul_pos (by positivity) (P.property.2 x hx hx')

def markedDual (hm : 0 < m) (h : ∀ i, d i * e i = m) (P : Marked d) : Marked e :=
  ⟨P.val.map (rotate d), dual_period hm h P⟩

theorem marked_ann (hm : 0 < m) (h : ∀ i, d i * e i = m) (P : Marked d) :
    annihilator P (markedDual hm h P) := by
  intro l
  obtain ⟨x, rfl⟩ := (rotate_bijective hm h).2 l
  change rotate d x ∈ P.val.map (rotate d) ↔ _
  simp only [rotate_mem hm h, rotate_pairing]
  exact P.property.1 x

theorem test_lattice (l : Space g) :
    integral l ↔ ∀ x : Space g, integral x → ∃ n : ℤ, pairing l x = (n : ℂ) := by
  constructor
  · intro hl x hx
    choose a b hab using hl
    choose c f hcf using hx
    refine ⟨∑ i, (a i*c i + b i*f i), ?_⟩
    simp [pairing, hab, hcf]
  · intro h i
    let u : Space g := fun j => if i = j then (1,0) else (0,0)
    let v : Space g := fun j => if i = j then (0,1) else (0,0)
    have hu : integral u := by
      intro j
      by_cases he : i = j
      · exact ⟨1, 0, by simp [u, he]⟩
      · exact ⟨0, 0, by simp [u, he]⟩
    have hv : integral v := by
      intro j
      by_cases he : i = j
      · exact ⟨0, 1, by simp [v, he]⟩
      · exact ⟨0, 0, by simp [v, he]⟩
    obtain ⟨a, ha⟩ := h u hu
    obtain ⟨b, hb⟩ := h v hv
    exact ⟨a, b, Prod.ext (by simpa [pairing, u, apply_ite, mul_ite] using ha)
      (by simpa [pairing, v, apply_ite, mul_ite] using hb)⟩

theorem dual_related (hm : 0 < m) (h : ∀ i, d i * e i = m)
    {P Q : Marked d} (hr : related P Q) : related (markedDual hm h P) (markedDual hm h Q) := by
  obtain ⟨U, hu, hp, ht⟩ := hr
  let T := LinearEquiv.ofBijective (rotate d) (rotate_bijective hm h)
  let V := (T.symm.trans U).trans T
  have hv (x : Space g) : V (rotate d x) = rotate d (U x) := by
    change T (U (T.symm (T x))) = T (U x)
    rw [LinearEquiv.symm_apply_apply]
  have hp' (l x : Space g) : pairing (V l) (U x) = pairing l x := by
    obtain ⟨y, rfl⟩ := (rotate_bijective hm h).2 l
    rw [hv, rotate_pairing, rotate_pairing, hp]
  refine ⟨V, ?_, ?_, ?_⟩
  · intro l
    rw [test_lattice l, test_lattice (V l)]
    constructor
    · intro hl y
      obtain ⟨x, rfl⟩ := U.surjective y
      rw [← hu, hp']
      exact hl x
    · intro hl x hx
      rw [← hp']
      exact hl (U x) ((hu x).mp hx)
  · intro l k
    obtain ⟨x, rfl⟩ := (rotate_bijective hm h).2 l
    obtain ⟨y, rfl⟩ := (rotate_bijective hm h).2 k
    rw [hv, hv, rotate_pol h, rotate_pol h, hp]
  · intro l
    obtain ⟨x, rfl⟩ := (rotate_bijective hm h).2 l
    rw [hv]
    change rotate d x ∈ P.val.map (rotate d) ↔ rotate d (U x) ∈ Q.val.map (rotate d)
    rw [rotate_mem hm h, rotate_mem hm h, ht]

def dual (hm : 0 < m) (h : ∀ i, d i * e i = m) : Orbit d → Orbit e :=
  Quot.map (markedDual hm h) (fun _ _ hr => dual_related hm h hr)

theorem analytic_family (hm : 0 < m) (h : ∀ i, d i * e i = m)
    {n : ℕ} (W : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → Orbit d) (hf : periodMap W f) :
    periodMap W (dual hm h ∘ f) := by
  intro z hz
  obtain ⟨b, hb, hp⟩ := hf z hz
  refine ⟨fun y i => rotate d (b y i), fun i => ?_, ?_⟩
  · let T := (rotate d).toContinuousLinearMap
    exact (T.analyticAt _).comp (hb i)
  · filter_upwards [hp] with y hy
    obtain ⟨P, hP, hq⟩ := hy
    refine ⟨markedDual hm h P, ?_, ?_⟩
    · change P.val.map (rotate d) = _
      rw [hP, Submodule.map_span, ← Set.range_comp]
      rfl
    · rw [Function.comp_apply, hq]
      rfl

theorem dual_action (hm : 0 < m) (h : ∀ i, d i * e i = m) :
    realizesDual (dual hm h) := by
  refine ⟨fun P => ⟨markedDual hm h P, marked_ann hm h P, rfl⟩,
    fun _ W f => analytic_family hm h W f, ?_⟩
  intro T M π p hπ hp
  choose s hs using hπ
  let F := fun y => dual hm h (forgetMark (p (s y)))
  have he : ∀ x, F (π x) = dual hm h (forgetMark (p x)) := by
    intro x
    exact congrArg (dual hm h) (Quot.sound (hp _ _ (hs (π x))))
  refine ⟨F, he, ?_⟩
  intro G hg
  funext y
  rw [← hs y]
  exact (hg (s y)).trans (he (s y)).symm

theorem inverse_marked (hm : 0 < m) (h : ∀ i, d i * e i = m)
    (h' : ∀ i, e i * d i = m) (P : Marked d) :
    markedDual hm h' (markedDual hm h P) = P := by
  apply Subtype.ext
  change (P.val.map (rotate d)).map (rotate e) = P.val
  have hn : -(m : ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [rotate_twice h]
    exact P.val.smul_mem _ hx
  · intro x hx
    let y := (-(m : ℂ))⁻¹ • x
    refine ⟨rotate d y, ⟨y, P.val.smul_mem _ hx, rfl⟩, ?_⟩
    rw [rotate_twice h]
    exact smul_inv_smul₀ hn x

theorem inverse_dual (hm : 0 < m) (h : ∀ i, d i * e i = m)
    (h' : ∀ i, e i * d i = m) : Function.LeftInverse (dual hm h') (dual hm h) := by
  intro q
  refine Quot.inductionOn q ?_
  intro P
  exact congrArg forgetMark (inverse_marked hm h h' P)

def ellipticPair (r : ℕ) (i : Fin (r+1)) : ℕ × ℕ :=
  (4 * (examplePair r i).1, 4 * (examplePair r i).2)

theorem elliptic_size (r : ℕ) (i : Fin (r+1)) :
    4 ≤ (ellipticPair r i).1 ∧ 4 ≤ (ellipticPair r i).2 ∧
    (ellipticPair r i).1 ∣ (ellipticPair r i).2 := by
  have h₁ : 0 < 2 ^ i.val := by positivity
  have h₂ : 0 < 2 ^ (2*r-i.val) := by positivity
  simp only [ellipticPair, examplePair]
  exact ⟨by omega, by omega, mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))⟩

theorem elliptic_card {k : ℕ} (h : 0 < k) : Fintype.card (ellipticBasis k) = k := by
  simp only [ellipticBasis, Fintype.card_sum, Fintype.card_fin]
  omega

theorem ell_count (r : ℕ) (i : Fin (r+1)) (n : ℕ) :
    ellipticHilbert (ellipticPair r i) n = if n = 0 then 1 else 16 * 2^(2*r) * n^2 := by
  by_cases h : n = 0
  · simp [h, ellipticHilbert, ellipticBasis]
  obtain ⟨ha, hb, _⟩ := elliptic_size r i
  have hn : 0 < n := Nat.pos_of_ne_zero h
  rw [if_neg h, ellipticHilbert, Fintype.card_prod, elliptic_card (Nat.mul_pos (by omega) hn),
    elliptic_card (Nat.mul_pos (by omega) hn)]
  simp only [ellipticPair]
  rw [← same_product r i]
  ring

theorem integral_values {p : ℕ × ℕ} (hp : p.1 ∣ p.2)
    {x y : Space 2} (hx : integral x) (hy : integral y) :
    ∃ z : ℤ, pol (blocks p) x y = (p.1 : ℂ) * z := by
  choose a b hab using hx
  choose c f hcf using hy
  obtain ⟨k, hk⟩ := hp
  refine ⟨a 0*f 0 - b 0*c 0 + k * (a 1*f 1 - b 1*c 1), ?_⟩
  simp [pol, Fin.sum_univ_two, blocks, hab, hcf, hk]
  ring

theorem divides_first {p q : ℕ × ℕ} (hq : q.1 ∣ q.2) (he : latticeIsometry p q) :
    q.1 ∣ p.1 := by
  obtain ⟨U, hu, hp⟩ := he
  let x : Space 2 := fun _ => (1,0)
  let y : Space 2 := fun i => if i = 0 then (0,1) else (0,0)
  have hx : integral x := fun _ => ⟨1,0, by simp [x]⟩
  have hy : integral y := by
    intro i
    by_cases h : i = 0
    · exact ⟨0,1, by simp [y, h]⟩
    · exact ⟨0,0, by simp [y, h]⟩
  obtain ⟨k, hk⟩ := integral_values hq ((hu x).mp hx) ((hu y).mp hy)
  rw [hp, show pol (blocks p) x y = (p.1 : ℂ) by simp [pol, Fin.sum_univ_two, blocks, x, y]] at hk
  have hd : (q.1 : ℤ) ∣ (p.1 : ℤ) := ⟨k, by exact_mod_cast hk⟩
  exact_mod_cast hd

theorem inverse_isometry {p q : ℕ × ℕ} (he : latticeIsometry p q) : latticeIsometry q p := by
  obtain ⟨U, hu, hp⟩ := he
  refine ⟨U.symm, fun x => ?_, fun x y => ?_⟩
  · simpa only [U.apply_symm_apply] using (hu (U.symm x)).symm
  · simpa only [U.apply_symm_apply] using (hp (U.symm x) (U.symm y)).symm

theorem ell_distinct (r : ℕ) (i j : Fin (r+1))
    (he : latticeIsometry (ellipticPair r i) (ellipticPair r j)) : i = j := by
  have ht := Nat.dvd_antisymm (divides_first (elliptic_size r i).2.2 (inverse_isometry he))
    (divides_first (elliptic_size r j).2.2 he)
  have strict : StrictMono (fun k => (ellipticPair r k).1) := by
    intro a b hab
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show a.val < b.val from hab)) (by decide : 0 < 4)
  exact strict.injective ht

theorem algebraic {D : Orbit d → Orbit e} (hD : realizesDual D) : descends D := by
  intro C _ O U R M A s t π c a p hπ ha detects hrel hol
  let f := D ∘ forgetMark ∘ p
  have hf : locallyLifted c f := fun n w hw =>
    hD.2.1 n w.1 _ (hol n w hw)
  obtain ⟨φ, hφ, uφ⟩ := ha.2 f hf
  have inv : s ≫ φ = t ≫ φ := by
    apply detects
    intro x
    apply ha.1.1
    rw [← Category.assoc, ← Category.assoc, hφ, hφ]
    exact congrArg D (Quot.sound (hrel x))
  obtain ⟨F, hF, uF⟩ := hπ.2 A φ inv
  refine ⟨F, fun x => ?_, fun G hG => uF G (uφ (π ≫ G) hG)⟩
  rw [hF]
  exact hφ x

theorem recover (k n : ℕ) :
    ∃ a b : ℤ, ∀ (G : Type) [AddCommGroup G] (l : G),
      a • ((k^n : ℕ) • l) + b • (((k+1)^n : ℕ) • l) = l := by
  have hc : Nat.Coprime k (k+1) := Nat.coprime_self_add_right.mpr (by simp)
  obtain ⟨a,b,h⟩ := (hc.pow n n).isCoprime
  refine ⟨a, b, fun G _ l => ?_⟩
  have hd : (a * (↑(k^n) : ℤ) + b * (↑((k+1)^n) : ℤ)) • l = l := by rw [h, one_smul]
  simpa only [add_smul, mul_smul, natCast_zsmul] using hd

theorem albaneseAnswer :
    (∀ r : ℕ, ∃ p : Fin (r+1) → ℕ × ℕ,
      (∀ i, productOK (p i)) ∧
      (∀ i n, hilbert (p i) n = if n = 0 then 1 else 2^(2*r) * (6*n-1)^2) ∧
      Function.Injective (fun i => albDim (p i))) ∧
    (∀ r : ℕ, ∃ p : Fin (r+1) → ℕ × ℕ,
      (∀ i, 4 ≤ (p i).1 ∧ 4 ≤ (p i).2 ∧ (p i).1 ∣ (p i).2) ∧
      (∀ i n, ellipticHilbert (p i) n = if n = 0 then 1 else 16 * 2^(2*r) * n^2) ∧
      (∀ i j, latticeIsometry (p i) (p j) → i = j)) ∧
    (∀ k n : ℕ, ∃ a b : ℤ, ∀ (G : Type) [AddCommGroup G] (l : G),
      a • ((k^n : ℕ) • l) + b • (((k+1)^n : ℕ) • l) = l) ∧
    (∀ (g : ℕ) (d e : Fin g → ℕ) (m : ℕ), 0 < m → (∀ i, d i * e i = m) →
      ∃ D : Orbit d ≃ Orbit e, realizesDual D ∧ realizesDual D.symm ∧ descends D) := by
  refine ⟨fun r => ⟨examplePair r, exampleOK r, count_formula r, (strict_q r).injective⟩,
    fun r => ⟨ellipticPair r, elliptic_size r, ell_count r, ell_distinct r⟩, recover, ?_⟩
  intro g d e m hm h
  have h' : ∀ i, e i * d i = m := fun i => (mul_comm _ _).trans (h i)
  exact ⟨⟨dual hm h, dual hm h', inverse_dual hm h h', inverse_dual hm h' h⟩,
    dual_action hm h, dual_action hm h', algebraic (dual_action hm h)⟩

end
end OMA.S_mo_446579

open OMA.S_mo_446579

theorem OMA.solution : type_of% @OMA.S_mo_446579.main := by
  exact albaneseAnswer
