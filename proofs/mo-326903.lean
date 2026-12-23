import OMAStatements.S_mo_326903
import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic

namespace OMA.S_mo_326903_Proof

open S_mo_326903
open scoped BigOperators RealInnerProductSpace
open Finset

private lemma unit_dist_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ ^ 2 = 2 - 2 * ⟪x, y⟫ := by
  rw [norm_sub_sq_real, hx, hy]
  ring

private lemma inner_of_packing {n : ℕ} {d : ℝ} (hd : 0 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin n))} (hS : IsSphericalPacking n d S)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    ⟪x, y⟫ ≤ 1 - d ^ 2 / 2 := by
  have h := hS.2 x hx y hy hne
  have hs : d ^ 2 ≤ ‖x - y‖ ^ 2 := by gcongr
  rw [unit_dist_sq (hS.1 x hx) (hS.1 y hy)] at hs
  linarith

private def sign (b : Bool) : ℝ := if b then 1 else -1

private lemma sign_ne_zero (b : Bool) : sign b ≠ 0 := by
  cases b <;> norm_num [sign]

private lemma sign_injective : Function.Injective sign := by
  intro b c h
  cases b <;> cases c <;> norm_num [sign] at *

private lemma orthoplex (n : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
      IsSphericalPacking n (Real.sqrt 2) S ∧ S.card = 2 * n := by
  classical
  let f : Bool × Fin n → EuclideanSpace ℝ (Fin n) :=
    fun p => EuclideanSpace.single p.2 (sign p.1)
  have hf : Function.Injective f := by
    intro ⟨b, i⟩ ⟨c, j⟩ h
    change EuclideanSpace.single i (sign b) = EuclideanSpace.single j (sign c) at h
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) h
    simp only [PiLp.single_apply, ↓reduceIte] at hi
    by_cases hij : j = i
    · subst j
      simp at hi
      rw [sign_injective hi]
    · rw [if_neg (Ne.symm hij)] at hi
      exact (sign_ne_zero b hi).elim
  have hunit (p) : ‖f p‖ = 1 := by
    rcases p with ⟨b, i⟩
    change ‖EuclideanSpace.single i (sign b)‖ = 1
    rw [PiLp.norm_single]
    cases b <;> norm_num [sign, Real.norm_eq_abs]
  refine ⟨univ.map ⟨f, hf⟩, ⟨?_, ?_⟩, by simp⟩
  · intro x hx
    rcases mem_map.mp hx with ⟨p, _, rfl⟩
    exact hunit p
  · intro x hx y hy hxy
    rcases mem_map.mp hx with ⟨⟨b, i⟩, _, rfl⟩
    rcases mem_map.mp hy with ⟨⟨c, j⟩, _, rfl⟩
    have hip : ⟪f (b, i), f (c, j)⟫ ≤ 0 := by
      change ⟪EuclideanSpace.single i (sign b), EuclideanSpace.single j (sign c)⟫ ≤ 0
      rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
      by_cases hij : j = i
      · subst j
        have hbc : b ≠ c := fun h => hxy (by rw [h])
        cases b <;> cases c <;> norm_num [sign] at *
      · simp [Ne.symm hij]
    have hs := unit_dist_sq (hunit (b, i)) (hunit (c, j))
    have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    change Real.sqrt 2 ≤ ‖f (b, i) - f (c, j)‖
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
    rw [hr, hs]
    linarith

open scoped InnerProductSpace in
private lemma nonpositive_card (n : ℕ) :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n → ∀ S : Finset E,
      (∀ x ∈ S, ‖x‖ = 1) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ⟪x, y⟫ ≤ 0) →
      S.card ≤ 2 * n := by
  classical
  induction n with
  | zero =>
    intro E _ _ _ hd S hunit _
    have : Subsingleton E := Module.finrank_zero_iff.mp hd
    have hS : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hh := hunit x hx
      rw [Subsingleton.elim x (0 : E), norm_zero] at hh
      norm_num at hh
    simp [hS]
  | succ n ih =>
    intro E _ _ _ hd S hunit hip
    rcases S.eq_empty_or_nonempty with hS | ⟨x, hx⟩
    · simp [hS]
    have hx0 : x ≠ 0 := by
      intro he
      simpa [he] using hunit x hx
    have hxx : ⟪x, x⟫ = 1 := by simp [hunit x hx]
    let L : Submodule ℝ E := ℝ ∙ x
    have hdim : Module.finrank ℝ Lᗮ = n := by
      have h := L.finrank_add_finrank_orthogonal
      have hL : Module.finrank ℝ L = 1 := finrank_span_singleton hx0
      omega
    let T := (S.erase x).erase (-x)
    have hT (y) (hy : y ∈ T) : y ≠ -x ∧ y ≠ x ∧ y ∈ S := by
      simpa only [T, mem_erase, and_assoc] using hy
    let p (y : E) : Lᗮ :=
      ⟨y - ⟪x, y⟫ • x, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
        rw [inner_sub_right, inner_smul_right, hxx, mul_one, sub_self])⟩
    have hp0 (y) (hy : y ∈ T) : p y ≠ 0 := by
      obtain ⟨hneg, hpos, hyS⟩ := hT y hy
      intro he
      have he' : y - ⟪x, y⟫ • x = 0 := congrArg Subtype.val he
      have heq := sub_eq_zero.mp he'
      have hn : |⟪x, y⟫| = 1 := by
        have h := congrArg norm heq
        simpa [norm_smul, hunit x hx, hunit y hyS, Real.norm_eq_abs] using h.symm
      have hinner : ⟪x, y⟫ ≤ 0 := hip x hx y hyS hpos.symm
      rw [abs_of_nonpos hinner] at hn
      have hn' : ⟪x, y⟫ = -1 := by linarith
      exact hneg (by simpa [hn'] using heq)
    have hp (y z) (hy : y ∈ T) (hz : z ∈ T) (hyz : y ≠ z) :
        ⟪p y, p z⟫ ≤ 0 := by
      obtain ⟨_, hyx, hyS⟩ := hT y hy
      obtain ⟨_, hzx, hzS⟩ := hT z hz
      have hxy := hip x hx y hyS hyx.symm
      have hxz := hip x hx z hzS hzx.symm
      have hyz' := hip y hyS z hzS hyz
      change ⟪y - ⟪x, y⟫ • x, z - ⟪x, z⟫ • x⟫ ≤ 0
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hxx, mul_one, real_inner_comm x y]
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hxy hxz]
    let f (y : E) : Lᗮ := ‖p y‖⁻¹ • p y
    have hf1 (y) (hy : y ∈ T) : ‖f y‖ = 1 := by
      have hh : 0 < ‖p y‖ := norm_pos_iff.mpr (hp0 y hy)
      change ‖‖p y‖⁻¹ • p y‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), inv_mul_cancel₀ hh.ne']
    have hfip (y z) (hy : y ∈ T) (hz : z ∈ T) (hyz : y ≠ z) :
        ⟪f y, f z⟫ ≤ 0 := by
      simp only [f, real_inner_smul_left, real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hp y z hy hz hyz))
    have hfinj : Set.InjOn f T := by
      intro y hy z hz he
      by_contra hn
      have hh := hfip y z hy hz hn
      rw [← he, real_inner_self_eq_norm_sq, hf1 y hy] at hh
      norm_num at hh
    let U := T.image f
    have hU : U.card ≤ 2 * n := ih Lᗮ hdim U (by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      exact hf1 z hz) (by
      intro y hy z hz hne
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
      exact hfip u v hu hv (fun he => hne (congrArg f he)))
    have hcard : U.card = T.card := card_image_iff.mpr hfinj
    have h₁ := card_erase_add_one hx
    have h₂ : (S.erase x).card ≤ T.card + 1 := by
      simpa [T, Nat.sub_le_iff_le_add] using
        (pred_card_le_card_erase (s := S.erase x) (a := -x))
    omega

private lemma threshold_bound (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hS : IsSphericalPacking n (Real.sqrt 2) S) : S.card ≤ 2 * n := by
  refine nonpositive_card n _ finrank_euclideanSpace_fin S hS.1 ?_
  intro x hx y hy hne
  have hh := inner_of_packing (Real.sqrt_nonneg 2) hS hx hy hne
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hh
  linarith

private lemma constant_bound (d : ℝ) (hd : Real.sqrt 2 < d) :
    ∃ C : ℝ, ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
      IsSphericalPacking n d S → (S.card : ℝ) ≤ C := by
  classical
  have hd0 : 0 ≤ d := (Real.sqrt_nonneg _).trans hd.le
  let a := d ^ 2 / 2 - 1
  have ha : 0 < a := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h : (Real.sqrt 2) ^ 2 < d ^ 2 := by gcongr
    dsimp [a]
    linarith
  refine ⟨1 + a⁻¹, ?_⟩
  intro n S hS
  by_cases h : S.Nonempty
  · let m : ℝ := S.card
    have hm : 0 < m := by
      dsimp [m]
      exact_mod_cast h.card_pos
    have hrow (x) (hx : x ∈ S) : (∑ y ∈ S, ⟪x, y⟫) ≤ 1 - a * (m - 1) := by
      rw [← sum_erase_add _ _ hx, real_inner_self_eq_norm_sq, hS.1 x hx]
      have hsum : (∑ y ∈ S.erase x, ⟪x, y⟫) ≤ ∑ _y ∈ S.erase x, -a := by
        apply sum_le_sum
        intro y hy
        obtain ⟨hne, hmem⟩ := mem_erase.mp hy
        have hh := inner_of_packing hd0 hS hx hmem hne.symm
        dsimp [a]
        linarith
      have hcard : ((S.erase x).card : ℝ) = m - 1 := by
        rw [card_erase_of_mem hx, Nat.cast_sub h.card_pos, Nat.cast_one]
      rw [sum_const, nsmul_eq_mul, hcard] at hsum
      linarith
    have hs : 0 ≤ ⟪∑ x ∈ S, x, ∑ x ∈ S, x⟫ := real_inner_self_nonneg
    rw [sum_inner] at hs
    simp only [inner_sum] at hs
    have hb := sum_le_sum hrow
    rw [sum_const, nsmul_eq_mul] at hb
    have hp : 0 ≤ m * (1 - a * (m - 1)) := hs.trans hb
    have hq := nonneg_of_mul_nonneg_right hp hm
    have hr : m - 1 ≤ 1 / a := (le_div_iff₀ ha).2 (by linarith [mul_comm a (m - 1)])
    rw [one_div] at hr
    linarith
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp only [card_empty, Nat.cast_zero]
    positivity

-- An exponential weight whose total mass on the cube is small enough.
private lemma weight_parameter (q : ℝ) (hq' : q < 1 / 2) :
    ∃ t : ℝ, 0 < t ∧ 1 + Real.exp (-t) < 2 * Real.exp (-t * q) := by
  let t := 1 / 2 - q
  have ht : 0 < t := sub_pos.mpr hq'
  have h₁ : 2 * q * (1 + t) < 1 := by
    have h := mul_pos ht (show 0 < 1 - q by linarith)
    dsimp [t] at *
    nlinarith
  have h₂ : (Real.exp t)⁻¹ ≤ (1 + t)⁻¹ := by
    apply inv_anti₀ (by linarith)
    simpa [add_comm] using Real.add_one_le_exp t
  have h₃ : 2 * q * t < t / (1 + t) := by
    apply (lt_div_iff₀ (by linarith : 0 < 1 + t)).mpr
    calc
      2 * q * t * (1 + t) = (2 * q * (1 + t)) * t := by ring
      _ < 1 * t := mul_lt_mul_of_pos_right h₁ ht
      _ = t := one_mul _
  have h₄ : (1 + t)⁻¹ + t / (1 + t) = 1 := by
    rw [inv_eq_one_div, ← add_div, div_self (by linarith : 1 + t ≠ 0)]
  refine ⟨t, ht, ?_⟩
  rw [Real.exp_neg]
  linarith [Real.add_one_le_exp (-t * q)]

private lemma weight_sum (n : ℕ) (t : ℝ) (x : Fin n → Bool) :
    (∑ y : Fin n → Bool, Real.exp (-t * (hammingDist x y : ℝ))) =
      (1 + Real.exp (-t)) ^ n := by
  classical
  let f (i : Fin n) (b : Bool) : ℝ := if x i ≠ b then Real.exp (-t) else 1
  have hprod (y : Fin n → Bool) :
      Real.exp (-t * (hammingDist x y : ℝ)) = ∏ i, f i (y i) := by
    rw [mul_comm, Real.exp_nat_mul]
    simp only [f, ← prod_filter, prod_const, hammingDist]
  calc
    _ = ∑ y : Fin n → Bool, ∏ i, f i (y i) := sum_congr rfl fun y _ => hprod y
    _ = ∏ i, ∑ b : Bool, f i b := (Fintype.prod_sum f).symm
    _ = ∏ _i : Fin n, (1 + Real.exp (-t)) := by
      apply prod_congr rfl
      intro i _
      cases h : x i <;> simp [f, h, add_comm]
    _ = _ := by simp

-- A largest code covers the cube by balls of the same Hamming radius.
private lemma large_code (q t : ℝ) (hq : 0 ≤ q) (ht : 0 < t) (n : ℕ) :
    ∃ T : Finset (Fin n → Bool),
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → q * (n : ℝ) ≤ (hammingDist x y : ℝ)) ∧
      (2 * Real.exp (-t * q) / (1 + Real.exp (-t))) ^ n ≤ (T.card : ℝ) := by
  classical
  let good (T : Finset (Fin n → Bool)) :=
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → q * (n : ℝ) ≤ (hammingDist x y : ℝ)
  let candidates := (univ : Finset (Fin n → Bool)).powerset.filter good
  have hcand (T : Finset (Fin n → Bool)) : T ∈ candidates ↔ good T := by
    simp [candidates]
  have hne : candidates.Nonempty := ⟨∅, (hcand _).mpr (by simp [good])⟩
  obtain ⟨T, hT, hmax⟩ := exists_max_image candidates card hne
  have hgood := (hcand T).mp hT
  have hcover (y : Fin n → Bool) :
      ∃ x ∈ T, (hammingDist x y : ℝ) ≤ q * n := by
    by_cases hy : y ∈ T
    · exact ⟨y, hy, by simpa using mul_nonneg hq (Nat.cast_nonneg n)⟩
    by_contra! hbad
    have hins : good (insert y T) := by
      intro u hu v hv huv
      rcases mem_insert.mp hu with hue | huT
      · subst u
        rcases mem_insert.mp hv with hve | hvT
        · exact (huv hve.symm).elim
        · rw [hammingDist_comm]
          exact (hbad v hvT).le
      · rcases mem_insert.mp hv with hve | hvT
        · subst v
          exact (hbad u huT).le
        · exact hgood u huT v hvT huv
    have h := hmax (insert y T) ((hcand _).mpr hins)
    rw [card_insert_of_notMem hy] at h
    omega
  have hpoint (y : Fin n → Bool) : Real.exp (-t * q) ^ n ≤
      ∑ x ∈ T, Real.exp (-t * (hammingDist x y : ℝ)) := by
    obtain ⟨x, hx, hxy⟩ := hcover y
    refine le_trans ?_ (single_le_sum (f := fun z => Real.exp (-t * (hammingDist z y : ℝ)))
      (fun z _ => (Real.exp_pos _).le) hx)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    calc
      (n : ℝ) * (-t * q) = (-t) * (q * n) := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr ht.le)
  have hsum := sum_le_sum (s := (univ : Finset (Fin n → Bool))) fun y _ => hpoint y
  rw [sum_comm] at hsum
  simp only [weight_sum, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hsum
  refine ⟨T, hgood, ?_⟩
  rw [div_pow, mul_pow]
  exact (div_le_iff₀ (by positivity)).mpr hsum

private noncomputable def cubePoint {n : ℕ} (x : Fin n → Bool) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => sign (x i) / Real.sqrt (n : ℝ)

private lemma cubePoint_injective {n : ℕ} (hn : 0 < (n : ℝ)) :
    Function.Injective (cubePoint (n := n)) := by
  intro x y he
  funext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) he
  change sign (x i) / Real.sqrt (n : ℝ) = sign (y i) / Real.sqrt (n : ℝ) at hi
  field_simp [(Real.sqrt_pos.mpr hn).ne'] at hi
  exact sign_injective hi

private lemma norm_cubePoint {n : ℕ} (hn : 0 < (n : ℝ)) (x : Fin n → Bool) :
    ‖cubePoint x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  have hi (i : Fin n) : (cubePoint x i) ^ 2 = 1 / (n : ℝ) := by
    change (sign (x i) / Real.sqrt (n : ℝ)) ^ 2 = _
    rw [div_pow, Real.sq_sqrt hn.le]
    cases x i <;> norm_num [sign]
  simp only [hi, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  field_simp

private lemma cube_dist_sq {n : ℕ} (hn : 0 < (n : ℝ)) (x y : Fin n → Bool) :
    ‖cubePoint x - cubePoint y‖ ^ 2 = (hammingDist x y : ℝ) * (4 / n) := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq]
  have hi (i : Fin n) :
      ((cubePoint x - cubePoint y) i) ^ 2 = if x i ≠ y i then (4 : ℝ) / n else 0 := by
    change (sign (x i) / Real.sqrt (n : ℝ) - sign (y i) / Real.sqrt (n : ℝ)) ^ 2 = _
    rw [← sub_div, div_pow, Real.sq_sqrt hn.le]
    cases x i <;> cases y i <;> norm_num [sign]
  simp only [hi, ← sum_filter, sum_const, nsmul_eq_mul, hammingDist]

private lemma exponential_bound (d : ℝ) (hd : 0 < d) (hd' : d < Real.sqrt 2) :
    ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ S : Finset (EuclideanSpace ℝ (Fin n)), IsSphericalPacking n d S ∧ c ^ n ≤ (S.card : ℝ) := by
  let q := d ^ 2 / 4
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : q < 1 / 2 := by
    have hs : d ^ 2 < (Real.sqrt 2) ^ 2 := by gcongr
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hs
    dsimp [q]
    linarith
  obtain ⟨t, ht, hweight⟩ := weight_parameter q hq'
  let c := 2 * Real.exp (-t * q) / (1 + Real.exp (-t))
  have hc : 1 < c := (lt_div_iff₀ (by positivity)).mpr (by simpa using hweight)
  refine ⟨c, hc, ?_⟩
  intro n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨T, hT, hcard⟩ := large_code q t hq ht n
  let f : (Fin n → Bool) ↪ EuclideanSpace ℝ (Fin n) :=
    ⟨cubePoint, cubePoint_injective hn'⟩
  refine ⟨T.map f, ⟨?_, ?_⟩, by simpa [c] using hcard⟩
  · intro x hx
    obtain ⟨u, _, rfl⟩ := mem_map.mp hx
    exact norm_cubePoint hn' u
  · intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    have huv := hT u hu v hv (fun he => hxy (congrArg f he))
    change d ≤ ‖cubePoint u - cubePoint v‖
    apply (sq_le_sq₀ hd.le (norm_nonneg _)).mp
    rw [cube_dist_sq hn']
    calc
      d ^ 2 = (q * (n : ℝ)) * (4 / n) := by
        dsimp [q]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right huv (by positivity)

end OMA.S_mo_326903_Proof

open OMA.S_mo_326903_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_326903.main := by
  exact ⟨exponential_bound, fun n => ⟨orthoplex n, threshold_bound n⟩, constant_bound⟩
