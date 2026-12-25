import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R3

-- Credit: @wholien
-- General graph expansion proof from https://github.com/lefttosolve2/open-math-agents/pull/356746
-- R3 measures the radius in units of the square root of half the vertex count.
open scoped Classical
open Finset Filter

namespace Green91H4

/-! ### Section 1: Elementary Fourier analysis on `Fin N → Bool` -/

private def flip {N : ℕ} (i : Fin N) (x : Fin N → Bool) : Fin N → Bool :=
  Function.update x i (!x i)

private lemma flip_apply_same {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    flip i x i = !x i := by
  simp [flip]

private lemma flip_apply_ne {N : ℕ} {i j : Fin N} (h : j ≠ i) (x : Fin N → Bool) :
    flip i x j = x j := by
  simp [flip, h]

private lemma flip_flip {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    flip i (flip i x) = x := by
  ext j
  by_cases h : j = i
  · subst h; simp [flip]
  · simp [flip, h]

private def flipEquiv {N : ℕ} (i : Fin N) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun := flip i
  invFun := flip i
  left_inv := flip_flip i
  right_inv := flip_flip i

private def chi {N : ℕ} (S : Finset (Fin N)) (x : Fin N → Bool) : ℝ :=
  ∏ i ∈ S, if x i then (-1 : ℝ) else 1

private lemma chi_empty {N : ℕ} (x : Fin N → Bool) : chi (∅ : Finset (Fin N)) x = 1 := by
  simp [chi]

private lemma chi_sq {N : ℕ} (S : Finset (Fin N)) (x : Fin N → Bool) : (chi S x) ^ 2 = 1 := by
  unfold chi
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  cases x i <;> norm_num

private lemma chi_flip_mem {N : ℕ} {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S)
    (x : Fin N → Bool) :
    chi S (flip i x) = -chi S x := by
  unfold chi
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
  have hrest :
      ∏ j ∈ S.erase i, (if flip i x j then (-1 : ℝ) else 1) =
        ∏ j ∈ S.erase i, (if x j then (-1 : ℝ) else 1) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [flip_apply_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, flip_apply_same]
  cases hx : x i <;> simp [hx]

private lemma chi_flip_not_mem {N : ℕ} {S : Finset (Fin N)} {i : Fin N} (hi : i ∉ S)
    (x : Fin N → Bool) :
    chi S (flip i x) = chi S x := by
  unfold chi
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j ≠ i := fun h => hi (h ▸ hj)
  rw [flip_apply_ne hne]

private noncomputable def expect {N : ℕ} (g : (Fin N → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin N → Bool, g x

private lemma expect_const {N : ℕ} (c : ℝ) : expect (N := N) (fun _ => c) = c := by
  unfold expect
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

private lemma expect_add {N : ℕ} (g h : (Fin N → Bool) → ℝ) :
    expect (fun x => g x + h x) = expect g + expect h := by
  unfold expect
  rw [Finset.sum_add_distrib, mul_add]

private lemma expect_sub {N : ℕ} (g h : (Fin N → Bool) → ℝ) :
    expect (fun x => g x - h x) = expect g - expect h := by
  unfold expect
  rw [Finset.sum_sub_distrib, mul_sub]

private lemma expect_mul_left {N : ℕ} (c : ℝ) (g : (Fin N → Bool) → ℝ) :
    expect (fun x => c * g x) = c * expect g := by
  unfold expect
  rw [← Finset.mul_sum]
  ring

private lemma expect_mono {N : ℕ} {g h : (Fin N → Bool) → ℝ} (hle : ∀ x, g x ≤ h x) :
    expect g ≤ expect h := by
  unfold expect
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hle x) (by positivity)

private lemma expect_nonneg {N : ℕ} {g : (Fin N → Bool) → ℝ} (hnn : ∀ x, 0 ≤ g x) :
    0 ≤ expect g := by
  simpa [expect_const] using expect_mono hnn

private lemma expect_sum {N : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin N → Bool) → ℝ) :
    expect (fun x => ∑ a ∈ s, g a x) = ∑ a ∈ s, expect (g a) := by
  unfold expect
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma expect_flip {N : ℕ} (i : Fin N) (g : (Fin N → Bool) → ℝ) :
    expect (fun x => g (flip i x)) = expect g := by
  unfold expect
  congr 1
  exact Equiv.sum_comp (flipEquiv i) g

private lemma expect_chi_mul_chi {N : ℕ} (S T : Finset (Fin N)) :
    expect (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    have h1 : (fun x : Fin N → Bool => chi S x * chi S x) = fun _ => 1 := by
      ext x; rw [← sq, chi_sq]
    rw [h1, expect_const]
  · simp only [hST, ↓reduceIte]
    have hex : ∃ i : Fin N, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra h
      push Not at h
      apply hST
      ext i
      exact ⟨fun hi => (h i).1 hi, fun hi => by by_contra hni; exact (h i).2 hni hi⟩
    rcases hex with ⟨i, ⟨hiS, hiT⟩ | ⟨hiS, hiT⟩⟩
    · have hneg : expect (fun x => chi S x * chi T x) =
          -expect (fun x => chi S x * chi T x) := by
        calc
          expect (fun x => chi S x * chi T x) =
              expect (fun x => chi S (flip i x) * chi T (flip i x)) :=
            (expect_flip i _).symm
          _ = expect (fun x => (-1 : ℝ) * (chi S x * chi T x)) := by
            congr 1; ext x; rw [chi_flip_mem hiS, chi_flip_not_mem hiT]; ring
          _ = -expect (fun x => chi S x * chi T x) := by
            rw [expect_mul_left]; ring
      linarith only [hneg]
    · have hneg : expect (fun x => chi S x * chi T x) =
          -expect (fun x => chi S x * chi T x) := by
        calc
          expect (fun x => chi S x * chi T x) =
              expect (fun x => chi S (flip i x) * chi T (flip i x)) :=
            (expect_flip i _).symm
          _ = expect (fun x => (-1 : ℝ) * (chi S x * chi T x)) := by
            congr 1; ext x; rw [chi_flip_not_mem hiS, chi_flip_mem hiT]; ring
          _ = -expect (fun x => chi S x * chi T x) := by
            rw [expect_mul_left]; ring
      linarith only [hneg]

private noncomputable def fhat {N : ℕ} (g : (Fin N → Bool) → ℝ) (S : Finset (Fin N)) : ℝ :=
  expect (fun x => g x * chi S x)

private lemma fhat_empty {N : ℕ} (g : (Fin N → Bool) → ℝ) : fhat g ∅ = expect g := by
  simp [fhat, chi_empty]

private lemma sum_chi_mul_chi {N : ℕ} (x y : Fin N → Bool) :
    ∑ S : Finset (Fin N), chi S y * chi S x = if y = x then (2 : ℝ) ^ N else 0 := by
  have hprod :
      ∑ S : Finset (Fin N), chi S y * chi S x =
        ∏ i : Fin N, (1 + (if y i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1)) := by
    have h1 :
        ∏ i ∈ (Finset.univ : Finset (Fin N)),
          (1 + (if y i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1)) =
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
            ∏ i ∈ S, ((if y i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1)) := by
      rw [Finset.prod_one_add]
    rw [h1, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold chi
    rw [Finset.prod_mul_distrib]
  rw [hprod]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte]
    have hterm : ∀ i : Fin N,
        1 + (if y i then (-1 : ℝ) else 1) * (if y i then (-1 : ℝ) else 1) = 2 := by
      intro i; cases y i <;> norm_num
    rw [Finset.prod_congr rfl fun i _ => hterm i]
    simp
  · simp only [hyx, ↓reduceIte]
    have hex : ∃ i : Fin N, y i ≠ x i := by
      by_contra h; push Not at h; exact hyx (funext h)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hy : y i <;> cases hx : x i <;> simp_all

private lemma fourier_expansion {N : ℕ} (g : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    g x = ∑ S : Finset (Fin N), fhat g S * chi S x := by
  unfold fhat expect
  have h1 :
      ∑ S : Finset (Fin N), (((2 : ℝ) ^ N)⁻¹ * ∑ y : Fin N → Bool, g y * chi S y) * chi S x =
        ∑ S : Finset (Fin N), ∑ y : Fin N → Bool, ((2 : ℝ) ^ N)⁻¹ * (g y * (chi S y * chi S x)) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [h1, Finset.sum_comm]
  have hinner : ∀ y : Fin N → Bool,
      ∑ S : Finset (Fin N), ((2 : ℝ) ^ N)⁻¹ * (g y * (chi S y * chi S x)) =
        ((2 : ℝ) ^ N)⁻¹ * g y * (if y = x then (2 : ℝ) ^ N else 0) := by
    intro y
    calc
      ∑ S : Finset (Fin N), ((2 : ℝ) ^ N)⁻¹ * (g y * (chi S y * chi S x)) =
          ∑ S : Finset (Fin N), (((2 : ℝ) ^ N)⁻¹ * g y) * (chi S y * chi S x) := by
        refine Finset.sum_congr rfl fun S _ => by ring
      _ = (((2 : ℝ) ^ N)⁻¹ * g y) * ∑ S : Finset (Fin N), chi S y * chi S x :=
        (Finset.mul_sum _ _ _).symm
      _ = ((2 : ℝ) ^ N)⁻¹ * g y * (if y = x then (2 : ℝ) ^ N else 0) := by
        rw [sum_chi_mul_chi]
  simp_rw [hinner]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp

private lemma plancherel {N : ℕ} (g h : (Fin N → Bool) → ℝ) :
    expect (fun x => g x * h x) = ∑ S : Finset (Fin N), fhat g S * fhat h S := by
  conv_lhs =>
    arg 1
    ext x
    rw [fourier_expansion g x, Finset.sum_mul]
  rw [expect_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  calc
    expect (fun x => fhat g S * chi S x * h x) =
        expect (fun x => fhat g S * (h x * chi S x)) := by
      congr 1; ext x; ring
    _ = fhat g S * fhat h S := expect_mul_left _ _

private lemma parseval {N : ℕ} (g : (Fin N → Bool) → ℝ) :
    expect (fun x => (g x) ^ 2) = ∑ S : Finset (Fin N), (fhat g S) ^ 2 := by
  simpa [sq] using plancherel g g

private lemma variance_eq {N : ℕ} (g : (Fin N → Bool) → ℝ) :
    expect (fun x => (g x) ^ 2) - (expect g) ^ 2 =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅, (fhat g S) ^ 2 := by
  rw [parseval, ← fhat_empty g,
    ← Finset.add_sum_erase Finset.univ (fun S => (fhat g S) ^ 2) (Finset.mem_univ ∅)]
  ring

/- ### Section 2: Bonami-Beckner L4-L2 hypercontractivity and low-degree Fourier tail bound -/

private noncomputable def noiseOp {N : ℕ} (ρ : ℝ) (g : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  ∑ S : Finset (Fin N), ρ ^ S.card * fhat g S * chi S x

private lemma fhat_noiseOp {N : ℕ} (ρ : ℝ) (g : (Fin N → Bool) → ℝ) (T : Finset (Fin N)) :
    fhat (noiseOp ρ g) T = ρ ^ T.card * fhat g T := by
  unfold fhat noiseOp
  simp_rw [Finset.sum_mul]
  rw [expect_sum]
  have hterm : ∀ S : Finset (Fin N),
      expect (fun x => ρ ^ S.card * fhat g S * chi S x * chi T x) =
        if S = T then ρ ^ S.card * fhat g S else 0 := by
    intro S
    calc
      expect (fun x => ρ ^ S.card * fhat g S * chi S x * chi T x) =
          expect (fun x => (ρ ^ S.card * fhat g S) * (chi S x * chi T x)) := by
        congr 1; ext x; ring
      _ = (ρ ^ S.card * fhat g S) * expect (fun x => chi S x * chi T x) :=
        expect_mul_left _ _
      _ = if S = T then ρ ^ S.card * fhat g S else 0 := by
        rw [expect_chi_mul_chi]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun S _ => hterm S, Finset.sum_ite_eq']
  simp [fhat]

private lemma noiseOp_selfAdj {N : ℕ} (ρ : ℝ) (g h : (Fin N → Bool) → ℝ) :
    expect (fun x => g x * noiseOp ρ h x) = expect (fun x => noiseOp ρ g x * h x) := by
  rw [plancherel, plancherel]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fhat_noiseOp, fhat_noiseOp]
  ring

private lemma expect_succ {N : ℕ} (g : (Fin (N + 1) → Bool) → ℝ) :
    expect g =
      (expect (fun y : Fin N → Bool => g (Fin.cons false y)) +
       expect (fun y : Fin N → Bool => g (Fin.cons true y))) / 2 := by
  unfold expect
  have hsum :
      ∑ x : Fin (N + 1) → Bool, g x =
        ∑ y : Fin N → Bool, g (Fin.cons false y) +
        ∑ y : Fin N → Bool, g (Fin.cons true y) := by
    let e : Bool × (Fin N → Bool) ≃ (Fin (N + 1) → Bool) :=
      Fin.consEquiv (fun _ : Fin (N + 1) => Bool)
    rw [← Equiv.sum_comp e g, Fintype.sum_prod_type]
    simp [e, Fin.consEquiv]
    ring
  rw [hsum, pow_succ]
  ring

private lemma chi_map_succ {N : ℕ} (T : Finset (Fin N)) (b : Bool) (y : Fin N → Bool) :
    chi (T.map (Fin.succEmb N)) (Fin.cons b y) = chi T y := by
  unfold chi
  rw [Finset.prod_map]
  simp [Fin.succEmb]

private lemma chi_insert_zero_map_succ {N : ℕ} (T : Finset (Fin N)) (b : Bool)
    (y : Fin N → Bool) :
    chi (insert (0 : Fin (N + 1)) (T.map (Fin.succEmb N))) (Fin.cons b y) =
      (if b then (-1 : ℝ) else 1) * chi T y := by
  have h0 : (0 : Fin (N + 1)) ∉ T.map (Fin.succEmb N) := by
    simp [Fin.succEmb]
  unfold chi
  rw [Finset.prod_insert h0, Fin.cons_zero]
  congr 1
  rw [Finset.prod_map]
  simp [Fin.succEmb]

private lemma expect_div_two {N : ℕ} (g : (Fin N → Bool) → ℝ) :
    expect (fun x => g x / 2) = expect g / 2 := by
  have : (fun x => g x / 2) = fun x => (1 / 2 : ℝ) * g x := by ext x; ring
  rw [this, expect_mul_left]; ring

private lemma fhat_succ_even {N : ℕ} (g : (Fin (N + 1) → Bool) → ℝ) (T : Finset (Fin N)) :
    fhat g (T.map (Fin.succEmb N)) =
      fhat (fun y => (g (Fin.cons false y) + g (Fin.cons true y)) / 2) T := by
  unfold fhat
  rw [expect_succ]
  simp only [chi_map_succ]
  rw [← expect_add, ← expect_div_two]
  congr 1
  ext y
  ring

private lemma fhat_succ_odd {N : ℕ} (g : (Fin (N + 1) → Bool) → ℝ) (T : Finset (Fin N)) :
    fhat g (insert 0 (T.map (Fin.succEmb N))) =
      fhat (fun y => (g (Fin.cons false y) - g (Fin.cons true y)) / 2) T := by
  unfold fhat
  rw [expect_succ]
  simp only [chi_insert_zero_map_succ]
  rw [← expect_add, ← expect_div_two]
  congr 1
  ext y
  simp
  ring

private lemma sum_finset_succ {N : ℕ} (F : Finset (Fin (N + 1)) → ℝ) :
    ∑ S : Finset (Fin (N + 1)), F S =
      ∑ T : Finset (Fin N), F (T.map (Fin.succEmb N)) +
      ∑ T : Finset (Fin N), F (insert 0 (T.map (Fin.succEmb N))) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin (N + 1)) => (0 : Fin (N + 1)) ∉ S)]
  congr 1
  · refine Finset.sum_bij (fun S _ => S.preimage Fin.succ (by intro a _ b _ h; exact Fin.succ_injective N h))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : (0 : Fin (N + 1)) ∉ S₁ := (Finset.mem_filter.mp hS₁).2
      have h2 : (0 : Fin (N + 1)) ∉ S₂ := (Finset.mem_filter.mp hS₂).2
      ext x
      refine Fin.cases ?_ (fun i => ?_) x
      · simp [h1, h2]
      · have h := Finset.ext_iff.mp heq i
        exact ⟨fun hi => Finset.mem_preimage.mp (h.mp (Finset.mem_preimage.mpr hi)),
          fun hi => Finset.mem_preimage.mp (h.mpr (Finset.mem_preimage.mpr hi))⟩
    · intro T _
      refine ⟨T.map (Fin.succEmb N), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.succEmb]⟩, ?_⟩
      ext i
      simp [Finset.mem_preimage, Fin.succEmb]
    · intro S hS
      have h0 : (0 : Fin (N + 1)) ∉ S := (Finset.mem_filter.mp hS).2
      congr 1
      ext x
      refine Fin.cases ?_ (fun i => ?_) x
      · simp [h0, Fin.succEmb]
      · constructor
        · intro hx
          exact Finset.mem_map.mpr ⟨i, Finset.mem_preimage.mpr hx, rfl⟩
        · intro hx
          rcases Finset.mem_map.mp hx with ⟨j, hj, hji⟩
          have he : j = i := Fin.succ_injective N hji
          subst he
          exact Finset.mem_preimage.mp hj
  · refine Finset.sum_bij (fun S _ => S.preimage Fin.succ (by intro a _ b _ h; exact Fin.succ_injective N h))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : (0 : Fin (N + 1)) ∈ S₁ := by simpa using (Finset.mem_filter.mp hS₁).2
      have h2 : (0 : Fin (N + 1)) ∈ S₂ := by simpa using (Finset.mem_filter.mp hS₂).2
      ext x
      refine Fin.cases ?_ (fun i => ?_) x
      · simp [h1, h2]
      · have h := Finset.ext_iff.mp heq i
        exact ⟨fun hi => Finset.mem_preimage.mp (h.mp (Finset.mem_preimage.mpr hi)),
          fun hi => Finset.mem_preimage.mp (h.mpr (Finset.mem_preimage.mpr hi))⟩
    · intro T _
      refine ⟨insert 0 (T.map (Fin.succEmb N)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      ext i
      simp [Finset.mem_preimage, Fin.succEmb]
    · intro S hS
      have h0 : (0 : Fin (N + 1)) ∈ S := by simpa using (Finset.mem_filter.mp hS).2
      congr 1
      ext x
      refine Fin.cases ?_ (fun i => ?_) x
      · simp [h0]
      · constructor
        · intro hx
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, Finset.mem_preimage.mpr hx, rfl⟩)
        · intro hx
          rcases Finset.mem_insert.mp hx with hzero | hmap
          · exact absurd hzero (Fin.succ_ne_zero i)
          · rcases Finset.mem_map.mp hmap with ⟨j, hj, hji⟩
            have he : j = i := Fin.succ_injective N hji
            subst he
            exact Finset.mem_preimage.mp hj

private lemma noiseOp_succ {N : ℕ} (ρ : ℝ) (g : (Fin (N + 1) → Bool) → ℝ)
    (b : Bool) (y : Fin N → Bool) :
    noiseOp ρ g (Fin.cons b y) =
      noiseOp ρ (fun z => (g (Fin.cons false z) + g (Fin.cons true z)) / 2) y +
      (if b then -ρ else ρ) *
        noiseOp ρ (fun z => (g (Fin.cons false z) - g (Fin.cons true z)) / 2) y := by
  unfold noiseOp
  rw [sum_finset_succ]
  congr 1
  · refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.card_map, fhat_succ_even, chi_map_succ]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    have h0 : (0 : Fin (N + 1)) ∉ T.map (Fin.succEmb N) := by simp [Fin.succEmb]
    rw [Finset.card_insert_of_notMem h0, Finset.card_map, pow_succ, fhat_succ_odd,
      chi_insert_zero_map_succ]
    cases b <;> simp <;> ring

private lemma expect_mul_le_sqrt_mul_sqrt {N : ℕ} (u v : (Fin N → Bool) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    expect (fun x => u x * v x) ≤
      Real.sqrt (expect (fun x => (u x) ^ 2)) * Real.sqrt (expect (fun x => (v x) ^ 2)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → Bool)) u v
  have h2 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hsq : (expect (fun x => u x * v x)) ^ 2 ≤
      expect (fun x => (u x) ^ 2) * expect (fun x => (v x) ^ 2) := by
    unfold expect
    have : (((2 : ℝ) ^ N)⁻¹ * ∑ x, u x * v x) ^ 2 =
        (((2 : ℝ) ^ N)⁻¹) ^ 2 * (∑ x, u x * v x) ^ 2 := by ring
    rw [this]
    have hmul : (((2 : ℝ) ^ N)⁻¹ * ∑ x, u x ^ 2) * (((2 : ℝ) ^ N)⁻¹ * ∑ x, v x ^ 2) =
        (((2 : ℝ) ^ N)⁻¹) ^ 2 * ((∑ x, u x ^ 2) * (∑ x, v x ^ 2)) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hcs (by positivity)
  have hnn : 0 ≤ expect (fun x => u x * v x) := expect_nonneg fun x => mul_nonneg (hu x) (hv x)
  rw [← Real.sqrt_mul (expect_nonneg fun x => sq_nonneg (u x))]
  exact Real.le_sqrt_of_sq_le hsq

private lemma bonami_beckner_L4 :
    ∀ {N : ℕ} (g : (Fin N → Bool) → ℝ),
      expect (fun x => (noiseOp ((Real.sqrt 3)⁻¹) g x) ^ 4) ≤
        (expect (fun x => (g x) ^ 2)) ^ 2
  | 0, g => by
    have hS : ∀ S : Finset (Fin 0), S = ∅ := fun S => Finset.eq_empty_of_isEmpty S
    have hno : ∀ x : Fin 0 → Bool, noiseOp ((Real.sqrt 3)⁻¹) g x = g x := by
      intro x
      rw [fourier_expansion g x]
      unfold noiseOp
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hS S]
      simp
    have huniq : ∀ x : Fin 0 → Bool, x = Fin.elim0 := fun x => funext fun i => i.elim0
    simp only [expect, hno, pow_zero, inv_one, one_mul, Finset.univ_unique, Finset.sum_singleton]
    have h4 : ∀ a : ℝ, a ^ 4 ≤ (a ^ 2) ^ 2 := fun a => le_of_eq (by ring)
    exact h4 _
  | N + 1, g => by
    set ρ : ℝ := (Real.sqrt 3)⁻¹
    set g0 : (Fin N → Bool) → ℝ := fun y => (g (Fin.cons false y) + g (Fin.cons true y)) / 2
    set g1 : (Fin N → Bool) → ℝ := fun y => (g (Fin.cons false y) - g (Fin.cons true y)) / 2
    set A : (Fin N → Bool) → ℝ := noiseOp ρ g0
    set B : (Fin N → Bool) → ℝ := noiseOp ρ g1
    have hρ2 : ρ ^ 2 = 1 / 3 := by
      simp only [ρ, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_div]
    have hρ4 : ρ ^ 4 ≤ 1 := by
      have : ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
      rw [this, hρ2]; norm_num
    have hstep :
        expect (fun x => (noiseOp ρ g x) ^ 4) =
          expect (fun y => (A y) ^ 4 + 6 * ρ ^ 2 * ((A y) ^ 2 * (B y) ^ 2) + ρ ^ 4 * (B y) ^ 4) := by
      rw [expect_succ]
      simp only [noiseOp_succ]
      rw [← expect_add, ← expect_div_two]
      congr 1
      ext y
      simp only [A, B, g0, g1, Bool.false_eq_true, ↓reduceIte]
      ring
    have hle1 :
        expect (fun x => (noiseOp ρ g x) ^ 4) ≤
          expect (fun y => (A y) ^ 4) + 2 * expect (fun y => (A y) ^ 2 * (B y) ^ 2) +
            expect (fun y => (B y) ^ 4) := by
      rw [hstep, expect_add, expect_add, expect_mul_left, expect_mul_left, hρ2]
      have hB4 : 0 ≤ expect (fun y => (B y) ^ 4) := expect_nonneg fun y => by positivity
      have hmul : ρ ^ 4 * expect (fun y => (B y) ^ 4) ≤ expect (fun y => (B y) ^ 4) := by
        nlinarith only [hρ4, hB4]
      linarith only [hmul]
    have hcs :
        expect (fun y => (A y) ^ 2 * (B y) ^ 2) ≤
          Real.sqrt (expect (fun y => (A y) ^ 4)) * Real.sqrt (expect (fun y => (B y) ^ 4)) := by
      have := expect_mul_le_sqrt_mul_sqrt (fun y => (A y) ^ 2) (fun y => (B y) ^ 2)
        (fun y => sq_nonneg _) (fun y => sq_nonneg _)
      simpa [← pow_mul] using this
    have ih0 : expect (fun y => (A y) ^ 4) ≤ (expect (fun y => (g0 y) ^ 2)) ^ 2 :=
      bonami_beckner_L4 g0
    have ih1 : expect (fun y => (B y) ^ 4) ≤ (expect (fun y => (g1 y) ^ 2)) ^ 2 :=
      bonami_beckner_L4 g1
    have h0nn : 0 ≤ expect (fun y => (g0 y) ^ 2) := expect_nonneg fun y => sq_nonneg _
    have h1nn : 0 ≤ expect (fun y => (g1 y) ^ 2) := expect_nonneg fun y => sq_nonneg _
    have hs0 : Real.sqrt (expect (fun y => (A y) ^ 4)) ≤ expect (fun y => (g0 y) ^ 2) :=
      Real.sqrt_le_iff.mpr ⟨h0nn, ih0⟩
    have hs1 : Real.sqrt (expect (fun y => (B y) ^ 4)) ≤ expect (fun y => (g1 y) ^ 2) :=
      Real.sqrt_le_iff.mpr ⟨h1nn, ih1⟩
    have hsq_split :
        expect (fun x => (g x) ^ 2) =
          expect (fun y => (g0 y) ^ 2) + expect (fun y => (g1 y) ^ 2) := by
      rw [expect_succ, ← expect_add, ← expect_add, ← expect_div_two]
      congr 1; ext y; simp only [g0, g1]; ring
    rw [hsq_split]
    have hprod_le :
        Real.sqrt (expect (fun y => (A y) ^ 4)) * Real.sqrt (expect (fun y => (B y) ^ 4)) ≤
          expect (fun y => (g0 y) ^ 2) * expect (fun y => (g1 y) ^ 2) :=
      mul_le_mul hs0 hs1 (Real.sqrt_nonneg _) h0nn
    nlinarith only [hle1, hcs, ih0, ih1, hprod_le]

private lemma bonami_beckner_L2_L43 {N : ℕ} (g : (Fin N → Bool) → ℝ) :
    expect (fun x => (noiseOp ((Real.sqrt 3)⁻¹) g x) ^ 2) ≤
      (expect (fun x => |g x| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 2) := by
  set ρ : ℝ := (Real.sqrt 3)⁻¹
  set h : (Fin N → Bool) → ℝ := noiseOp ρ g
  set E2 : ℝ := expect (fun x => (h x) ^ 2)
  have hE2_nn : 0 ≤ E2 := expect_nonneg fun x => sq_nonneg _
  by_cases hzero : E2 = 0
  · rw [hzero]
    exact Real.rpow_nonneg (expect_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) _
  · have hE2_pos : 0 < E2 := lt_of_le_of_ne hE2_nn (Ne.symm hzero)
    have hself : E2 = expect (fun x => g x * noiseOp ρ h x) := by
      have : E2 = expect (fun x => noiseOp ρ g x * h x) := by
        simp only [E2, h, sq]
      rw [this, ← noiseOp_selfAdj]
    have hconj : Real.HolderConjugate ((4 : ℝ) / 3) 4 := by
      constructor <;> norm_num
    have hholder :=
      Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin N → Bool))
        (fun x => |g x|) (fun x => |noiseOp ρ h x|) hconj
    have hsum_le :
        ∑ x : Fin N → Bool, g x * noiseOp ρ h x ≤
          (∑ x : Fin N → Bool, |g x| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) *
            (∑ x : Fin N → Bool, |noiseOp ρ h x| ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
      calc
        ∑ x : Fin N → Bool, g x * noiseOp ρ h x ≤
            ∑ x : Fin N → Bool, |g x| * |noiseOp ρ h x| :=
          Finset.sum_le_sum fun x _ => by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ _ := by
          simpa [one_div] using hholder
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hscale :
        ((2 : ℝ) ^ N)⁻¹ = (((2 : ℝ) ^ N)⁻¹) ^ ((3 : ℝ) / 4) * (((2 : ℝ) ^ N)⁻¹) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add (by positivity)]
      norm_num
    have hexp_le :
        E2 ≤ (expect (fun x => |g x| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) *
          (expect (fun x => (noiseOp ρ h x) ^ 4)) ^ ((1 : ℝ) / 4) := by
      rw [hself]
      unfold expect
      calc
        ((2 : ℝ) ^ N)⁻¹ * ∑ x, g x * noiseOp ρ h x ≤
            ((2 : ℝ) ^ N)⁻¹ *
              ((∑ x, |g x| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) *
                (∑ x, |noiseOp ρ h x| ^ (4 : ℝ)) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((((2 : ℝ) ^ N)⁻¹ * ∑ x, |g x| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4)) *
              ((((2 : ℝ) ^ N)⁻¹ * ∑ x, (noiseOp ρ h x) ^ 4) ^ ((1 : ℝ) / 4)) := by
          have habs4 : ∀ x, |noiseOp ρ h x| ^ (4 : ℝ) = (noiseOp ρ h x) ^ 4 := by
            intro x
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
          simp_rw [habs4]
          rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _),
              Real.mul_rpow (by positivity) (Finset.sum_nonneg fun x _ => by positivity)]
          calc
            ((2 : ℝ) ^ N)⁻¹ *
                ((∑ x, |g x| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) *
                  (∑ x, (noiseOp ρ h x) ^ 4) ^ ((1 : ℝ) / 4)) =
                ((((2 : ℝ) ^ N)⁻¹) ^ ((3 : ℝ) / 4) * (((2 : ℝ) ^ N)⁻¹) ^ ((1 : ℝ) / 4)) *
                  ((∑ x, |g x| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) *
                    (∑ x, (noiseOp ρ h x) ^ 4) ^ ((1 : ℝ) / 4)) := by rw [← hscale]
            _ = _ := by ring
    have hL4 :
        (expect (fun x => (noiseOp ρ h x) ^ 4)) ^ ((1 : ℝ) / 4) ≤ E2 ^ ((1 : ℝ) / 2) := by
      have hbb := bonami_beckner_L4 h
      calc
        (expect (fun x => (noiseOp ρ h x) ^ 4)) ^ ((1 : ℝ) / 4) ≤
            (E2 ^ 2) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (expect_nonneg fun x => by positivity) hbb (by norm_num)
        _ = E2 ^ ((1 : ℝ) / 2) := by
          rw [show E2 ^ 2 = E2 ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
              ← Real.rpow_mul hE2_nn]
          norm_num
    have hbound : E2 ≤ (expect (fun x => |g x| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) * E2 ^ ((1 : ℝ) / 2) :=
      le_trans hexp_le (mul_le_mul_of_nonneg_left hL4
        (Real.rpow_nonneg (expect_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) _))
    have hhalf : E2 ^ ((1 : ℝ) / 2) ≤ (expect (fun x => |g x| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) := by
      have hsplit : E2 = E2 ^ ((1 : ℝ) / 2) * E2 ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hE2_pos]; norm_num
      have hpos_half : 0 < E2 ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hE2_pos _
      nlinarith only [hbound, hsplit, hpos_half]
    have hsq := mul_self_le_mul_self (Real.rpow_nonneg hE2_nn _) hhalf
    have hlhs : E2 ^ ((1 : ℝ) / 2) * E2 ^ ((1 : ℝ) / 2) = E2 := by
      rw [← Real.rpow_add hE2_pos]; norm_num
    have hrhs :
        (expect (fun x => |g x| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) *
          (expect (fun x => |g x| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 4) =
          (expect (fun x => |g x| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 2) := by
      set M := expect (fun x => |g x| ^ ((4 : ℝ) / 3))
      have hM : 0 ≤ M := expect_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
      by_cases hM0 : M = 0
      · simp [hM0]
      · rw [← Real.rpow_add (lt_of_le_of_ne hM (Ne.symm hM0))]; norm_num
    linarith only [hsq, hlhs, hrhs]

private def boolToReal {N : ℕ} (f : (Fin N → Bool) → Bool) (x : Fin N → Bool) : ℝ :=
  if f x then 1 else 0

private noncomputable def infl {N : ℕ} (f : (Fin N → Bool) → Bool) (i : Fin N) : ℝ :=
  expect (fun x => if f x ≠ f (flip i x) then (1 : ℝ) else 0)

private lemma infl_nonneg {N : ℕ} (f : (Fin N → Bool) → Bool) (i : Fin N) : 0 ≤ infl f i :=
  expect_nonneg fun x => by split_ifs <;> norm_num

private noncomputable def coordDeriv {N : ℕ} (f : (Fin N → Bool) → Bool) (i : Fin N)
    (x : Fin N → Bool) : ℝ :=
  (boolToReal f (Function.update x i false) - boolToReal f (Function.update x i true)) / 2

private lemma coordDeriv_flip {N : ℕ} (f : (Fin N → Bool) → Bool) (i : Fin N)
    (x : Fin N → Bool) :
    coordDeriv f i (flip i x) = coordDeriv f i x := by
  simp [coordDeriv, flip]

private lemma abs_coordDeriv {N : ℕ} (f : (Fin N → Bool) → Bool) (i : Fin N)
    (x : Fin N → Bool) :
    |coordDeriv f i x| = if f x ≠ f (flip i x) then (1 / 2 : ℝ) else 0 := by
  unfold coordDeriv boolToReal
  have h1 : Function.update x i false = if x i then flip i x else x := by
    ext j
    by_cases h : j = i
    · subst h; cases hx : x j <;> simp [flip, hx]
    · cases hx : x i <;> simp [flip, h]
  have h2 : Function.update x i true = if x i then x else flip i x := by
    ext j
    by_cases h : j = i
    · subst h; cases hx : x j <;> simp [flip, hx]
    · cases hx : x i <;> simp [flip, h]
  rw [h1, h2]
  cases x i <;> cases hfx : f x <;> cases hfl : f (flip i x) <;> simp [hfx, hfl] <;> norm_num

private lemma fhat_coordDeriv {N : ℕ} (f : (Fin N → Bool) → Bool) (i : Fin N)
    (T : Finset (Fin N)) :
    fhat (coordDeriv f i) T = if i ∈ T then 0 else fhat (boolToReal f) (insert i T) := by
  by_cases hi : i ∈ T
  · simp only [hi, ↓reduceIte]
    have hneg : fhat (coordDeriv f i) T = -fhat (coordDeriv f i) T := by
      unfold fhat
      calc
        expect (fun x => coordDeriv f i x * chi T x) =
            expect (fun x => coordDeriv f i (flip i x) * chi T (flip i x)) :=
          (expect_flip i _).symm
        _ = expect (fun x => (-1 : ℝ) * (coordDeriv f i x * chi T x)) := by
          congr 1; ext x; rw [coordDeriv_flip, chi_flip_mem hi]; ring
        _ = -expect (fun x => coordDeriv f i x * chi T x) := by
          rw [expect_mul_left]; ring
    linarith only [hneg]
  · simp only [hi, ↓reduceIte]
    unfold fhat
    have havg :
        expect (fun x => boolToReal f x * chi (insert i T) x) =
          expect (fun x =>
            (boolToReal f x * chi (insert i T) x +
              boolToReal f (flip i x) * chi (insert i T) (flip i x)) / 2) := by
      have hfl := expect_flip i (fun x => boolToReal f x * chi (insert i T) x)
      rw [expect_div_two, expect_add, hfl]
      ring
    rw [havg]
    congr 1
    ext x
    have hchi : chi (insert i T) x = (if x i then (-1 : ℝ) else 1) * chi T x := by
      unfold chi; rw [Finset.prod_insert hi]
    have hchif : chi (insert i T) (flip i x) = -(if x i then (-1 : ℝ) else 1) * chi T x := by
      rw [chi_flip_mem (Finset.mem_insert_self i T), hchi]; ring
    have hu0 : Function.update x i false = if x i then flip i x else x := by
      ext j
      by_cases h : j = i
      · subst h; cases hx : x j <;> simp [flip, hx]
      · cases hx : x i <;> simp [flip, h]
    have hu1 : Function.update x i true = if x i then x else flip i x := by
      ext j
      by_cases h : j = i
      · subst h; cases hx : x j <;> simp [flip, hx]
      · cases hx : x i <;> simp [flip, h]
    unfold coordDeriv
    rw [hchi, hchif, hu0, hu1]
    cases x i <;> simp <;> ring

private lemma low_degree_tail_bound {N : ℕ} (f : (Fin N → Bool) → Bool) (d : ℕ) (hd : 1 ≤ d) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ d),
        (fhat (boolToReal f) S) ^ 2 ≤
      ((3 : ℝ) ^ (d - 1) / 4) * ∑ i : Fin N, (infl f i) ^ ((3 : ℝ) / 2) := by
  set ρ : ℝ := (Real.sqrt 3)⁻¹
  have hρ2 : ρ ^ 2 = (3 : ℝ)⁻¹ := by
    simp only [ρ, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hper_i : ∀ i : Fin N,
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => i ∈ S),
          ((3 : ℝ)⁻¹) ^ (S.card - 1) * (fhat (boolToReal f) S) ^ 2 ≤
        (1 / 4 : ℝ) * (infl f i) ^ ((3 : ℝ) / 2) := by
    intro i
    have hbb := bonami_beckner_L2_L43 (coordDeriv f i)
    have hlhs :
        expect (fun x => (noiseOp ρ (coordDeriv f i) x) ^ 2) =
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => i ∈ S),
            ((3 : ℝ)⁻¹) ^ (S.card - 1) * (fhat (boolToReal f) S) ^ 2 := by
      rw [parseval]
      simp_rw [fhat_noiseOp, fhat_coordDeriv]
      have hrewrite :
          ∑ T : Finset (Fin N), (ρ ^ T.card * if i ∈ T then 0 else fhat (boolToReal f) (insert i T)) ^ 2 =
            ∑ T ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun T => i ∉ T),
              ((3 : ℝ)⁻¹) ^ T.card * (fhat (boolToReal f) (insert i T)) ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin N) => i ∉ T)]
        have hzero :
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin N) => ¬i ∉ T),
              (ρ ^ T.card * if i ∈ T then 0 else fhat (boolToReal f) (insert i T)) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun T hT => ?_
          have hi : i ∈ T := by simpa using (Finset.mem_filter.mp hT).2
          simp [hi]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hi : i ∉ T := (Finset.mem_filter.mp hT).2
        simp only [hi, ↓reduceIte, mul_pow]
        congr 1
        rw [← pow_mul, mul_comm T.card 2, pow_mul, hρ2]
      rw [hrewrite]
      refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
      · intro T _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 : i ∉ T₁ := (Finset.mem_filter.mp hT₁).2
        have h2 : i ∉ T₂ := (Finset.mem_filter.mp hT₂).2
        have := congrArg (fun S => S.erase i) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      · intro S hS
        have hi : i ∈ S := (Finset.mem_filter.mp hS).2
        exact ⟨S.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩,
          Finset.insert_erase hi⟩
      · intro T hT
        have hi : i ∉ T := (Finset.mem_filter.mp hT).2
        rw [Finset.card_insert_of_notMem hi, Nat.add_sub_cancel]
    have hrhs :
        (expect (fun x => |coordDeriv f i x| ^ ((4 : ℝ) / 3))) ^ ((3 : ℝ) / 2) =
          (1 / 4 : ℝ) * (infl f i) ^ ((3 : ℝ) / 2) := by
      have hexp :
          expect (fun x => |coordDeriv f i x| ^ ((4 : ℝ) / 3)) =
            (1 / 2 : ℝ) ^ ((4 : ℝ) / 3) * infl f i := by
        unfold infl
        rw [← expect_mul_left]
        congr 1; ext x
        rw [abs_coordDeriv]
        split_ifs
        · ring
        · simp
      rw [hexp, Real.mul_rpow (by positivity) (infl_nonneg f i),
        ← Real.rpow_mul (by positivity)]
      norm_num
    linarith only [hbb, hlhs, hrhs]
  have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => hper_i i
  rw [← Finset.mul_sum] at hsum_all
  have hswap :
      ∑ i : Fin N, ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => i ∈ S),
          ((3 : ℝ)⁻¹) ^ (S.card - 1) * (fhat (boolToReal f) S) ^ 2 =
        ∑ S : Finset (Fin N), (S.card : ℝ) * ((3 : ℝ)⁻¹) ^ (S.card - 1) * (fhat (boolToReal f) S) ^ 2 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hswap] at hsum_all
  have hsub :
      ((3 : ℝ)⁻¹) ^ (d - 1) *
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ d),
          (fhat (boolToReal f) S) ^ 2 ≤
        ∑ S : Finset (Fin N), (S.card : ℝ) * ((3 : ℝ)⁻¹) ^ (S.card - 1) * (fhat (boolToReal f) S) ^ 2 := by
    rw [Finset.mul_sum]
    calc
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => 1 ≤ S.card ∧ S.card ≤ d),
          ((3 : ℝ)⁻¹) ^ (d - 1) * (fhat (boolToReal f) S) ^ 2 ≤
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => 1 ≤ S.card ∧ S.card ≤ d),
          (S.card : ℝ) * ((3 : ℝ)⁻¹) ^ (S.card - 1) * (fhat (boolToReal f) S) ^ 2 := by
        refine Finset.sum_le_sum fun S hS => ?_
        rcases (Finset.mem_filter.mp hS).2 with ⟨h1, hle⟩
        have hSc : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h1
        have hpow : ((3 : ℝ)⁻¹) ^ (d - 1) ≤ ((3 : ℝ)⁻¹) ^ (S.card - 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.sub_le_sub_right hle 1)
        have hmul : ((3 : ℝ)⁻¹) ^ (d - 1) ≤ (S.card : ℝ) * ((3 : ℝ)⁻¹) ^ (S.card - 1) := by
          nlinarith only [hSc, hpow, show (0 : ℝ) ≤ ((3 : ℝ)⁻¹) ^ (S.card - 1) by positivity]
        exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
      _ ≤ ∑ S : Finset (Fin N),
          (S.card : ℝ) * ((3 : ℝ)⁻¹) ^ (S.card - 1) * (fhat (boolToReal f) S) ^ 2 := by
        refine Finset.sum_le_univ_sum_of_nonneg fun S => by positivity
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (d - 1) := by positivity
  have hmul3 := mul_le_mul_of_nonneg_left (le_trans hsub hsum_all) h3pos.le
  have hcancel : (3 : ℝ) ^ (d - 1) * (((3 : ℝ)⁻¹) ^ (d - 1) *
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => 1 ≤ S.card ∧ S.card ≤ d),
        (fhat (boolToReal f) S) ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => 1 ≤ S.card ∧ S.card ≤ d),
        (fhat (boolToReal f) S) ^ 2 := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
  rw [hcancel] at hmul3
  linarith only [hmul3]

/- ### Section 3: One-sided Talagrand inequality (Eldan-Kindler-Lifshitz-Minzer) -/

private def posSens {N : ℕ} (f : (Fin N → Bool) → Bool) (x : Fin N → Bool) : ℕ :=
  if f x then 0 else ((Finset.univ : Finset (Fin N)).filter (fun i => f (flip i x) = true)).card

private lemma abs_fhat_singleton_le_posEdge {N : ℕ} (f : (Fin N → Bool) → Bool) (i : Fin N) :
    |fhat (boolToReal f) {i}| ≤
      expect (fun x => if f x = false ∧ f (flip i x) = true then (1 : ℝ) else 0) := by
  have hstep1 : |fhat (boolToReal f) {i}| ≤ (1 / 2 : ℝ) * infl f i := by
    have hfl := expect_flip i (fun x => boolToReal f x * chi {i} x)
    have havg :
        fhat (boolToReal f) {i} =
          expect (fun x =>
            (boolToReal f x - boolToReal f (flip i x)) * chi {i} x / 2) := by
      unfold fhat
      have hchi : ∀ x, chi {i} (flip i x) = -chi {i} x :=
        fun x => chi_flip_mem (Finset.mem_singleton_self i) x
      have : expect (fun x => boolToReal f x * chi {i} x) =
          (1 / 2 : ℝ) * (expect (fun x => boolToReal f x * chi {i} x) +
            expect (fun x => boolToReal f (flip i x) * chi {i} (flip i x))) := by
        rw [hfl]; ring
      rw [this, ← expect_add, ← expect_mul_left]
      congr 1; ext x; rw [hchi x]; ring
    rw [havg]
    unfold infl expect
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ N)⁻¹)]
    calc
      ((2 : ℝ) ^ N)⁻¹ * |∑ x, (boolToReal f x - boolToReal f (flip i x)) * chi {i} x / 2| ≤
          ((2 : ℝ) ^ N)⁻¹ * ∑ x, |(boolToReal f x - boolToReal f (flip i x)) * chi {i} x / 2| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = (1 / 2 : ℝ) * (((2 : ℝ) ^ N)⁻¹ * ∑ x, if f x ≠ f (flip i x) then (1 : ℝ) else 0) := by
        rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hch : |chi {i} x| = 1 := by
          simp [chi]; cases x i <;> norm_num
        rw [abs_div, abs_mul, hch, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        unfold boolToReal
        cases hfx : f x <;> cases hfl : f (flip i x) <;> simp [hfx, hfl] <;> norm_num
  have hstep2 :
      infl f i = 2 * expect (fun x => if f x = false ∧ f (flip i x) = true then (1 : ℝ) else 0) := by
    have hfl := expect_flip i (fun x => if f x = false ∧ f (flip i x) = true then (1 : ℝ) else 0)
    have hsum :
        expect (fun x => if f x = false ∧ f (flip i x) = true then (1 : ℝ) else 0) +
          expect (fun x => if f (flip i x) = false ∧ f (flip i (flip i x)) = true then (1 : ℝ) else 0) =
          infl f i := by
      rw [← expect_add]
      unfold infl
      congr 1; ext x
      rw [flip_flip]
      cases hfx : f x <;> cases hfl : f (flip i x) <;> simp [hfx, hfl] <;> norm_num
    linarith only [hfl, hsum]
  linarith only [hstep1, hstep2]

private lemma minkowski_l2_finset {α β : Type*} (s : Finset α) (t : Finset β) (v : α → β → ℝ) :
    ∑ j ∈ t, (∑ a ∈ s, v a j) ^ 2 ≤
      (∑ a ∈ s, Real.sqrt (∑ j ∈ t, (v a j) ^ 2)) ^ 2 := by
  have hlhs : ∑ j ∈ t, (∑ a ∈ s, v a j) ^ 2 =
      ∑ a ∈ s, ∑ b ∈ s, ∑ j ∈ t, v a j * v b j := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  have hrhs : (∑ a ∈ s, Real.sqrt (∑ j ∈ t, (v a j) ^ 2)) ^ 2 =
      ∑ a ∈ s, ∑ b ∈ s,
        Real.sqrt (∑ j ∈ t, (v a j) ^ 2) * Real.sqrt (∑ j ∈ t, (v b j) ^ 2) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  rw [hlhs, hrhs]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq t (v a) (v b)
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le hcs

private lemma level1_le_posSens {N : ℕ} (f : (Fin N → Bool) → Bool) :
    ∑ i : Fin N, (fhat (boolToReal f) {i}) ^ 2 ≤
      expect (fun x => Real.sqrt (posSens f x : ℝ)) := by
  set v : (Fin N → Bool) → Fin N → ℝ :=
    fun x i => if f x = false ∧ f (flip i x) = true then 1 else 0
  have hv_sq : ∀ x : Fin N → Bool,
      ∑ i : Fin N, (v x i) ^ 2 = (posSens f x : ℝ) := by
    intro x
    unfold posSens
    cases hx : f x
    · simp only [Bool.false_eq_true, ↓reduceIte, v, hx, true_and]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> norm_num
    · simp [v, hx]
  have hmink := minkowski_l2_finset (Finset.univ : Finset (Fin N → Bool)) (Finset.univ : Finset (Fin N)) v
  simp_rw [hv_sq] at hmink
  have hsqrt_le :
      Real.sqrt (∑ i : Fin N, (fhat (boolToReal f) {i}) ^ 2) ≤
        expect (fun x => Real.sqrt (posSens f x : ℝ)) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hsq : ∑ i : Fin N, (fhat (boolToReal f) {i}) ^ 2 ≤
        (expect (fun x => Real.sqrt (posSens f x : ℝ))) ^ 2 := by
      calc
        ∑ i : Fin N, (fhat (boolToReal f) {i}) ^ 2 =
            ∑ i : Fin N, |fhat (boolToReal f) {i}| ^ 2 := by
          simp_rw [sq_abs]
        _ ≤ ∑ i : Fin N, (expect (fun x => v x i)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_fhat_singleton_le_posEdge f i) 2
        _ = (((2 : ℝ) ^ N)⁻¹) ^ 2 * ∑ i : Fin N, (∑ x : Fin N → Bool, v x i) ^ 2 := by
          unfold expect
          simp_rw [mul_pow, ← Finset.mul_sum]
        _ ≤ (((2 : ℝ) ^ N)⁻¹) ^ 2 * (∑ x : Fin N → Bool, Real.sqrt (posSens f x : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hmink (by positivity)
        _ = (expect (fun x => Real.sqrt (posSens f x : ℝ))) ^ 2 := by
          unfold expect; ring
    exact Real.sqrt_le_iff.mpr ⟨expect_nonneg fun x => Real.sqrt_nonneg _, hsq⟩
  have hle1 : ∑ i : Fin N, (fhat (boolToReal f) {i}) ^ 2 ≤ 1 := by
    have hsub : ∑ i : Fin N, (fhat (boolToReal f) {i}) ^ 2 ≤
        ∑ S : Finset (Fin N), (fhat (boolToReal f) S) ^ 2 := by
      have hinj : Function.Injective (fun i : Fin N => ({i} : Finset (Fin N))) :=
        Finset.singleton_injective
      rw [← Finset.sum_image (f := fun S => (fhat (boolToReal f) S) ^ 2)
        (g := fun i : Fin N => ({i} : Finset (Fin N))) (fun a _ b _ h => hinj h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun S => sq_nonneg _
    have hparse : ∑ S : Finset (Fin N), (fhat (boolToReal f) S) ^ 2 ≤ 1 := by
      rw [← parseval]
      have h1 : ∀ x, (boolToReal f x) ^ 2 ≤ 1 := by
        intro x; unfold boolToReal; cases f x <;> norm_num
      simpa [expect_const] using expect_mono h1
    exact le_trans hsub hparse
  have hnn : 0 ≤ ∑ i : Fin N, (fhat (boolToReal f) {i}) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hself_le_sqrt : ∑ i : Fin N, (fhat (boolToReal f) {i}) ^ 2 ≤
      Real.sqrt (∑ i : Fin N, (fhat (boolToReal f) {i}) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hnn, hle1]
  exact le_trans hself_le_sqrt hsqrt_le

private lemma sum_powerset_weight {α : Type*} [DecidableEq α] (p : ℝ) (U : Finset α) :
    ∑ K ∈ U.powerset, p ^ K.card * (1 - p) ^ (U.card - K.card) = 1 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      have h1 :
          ∑ K ∈ s.powerset, p ^ K.card * (1 - p) ^ ((insert a s).card - K.card) =
            (1 - p) * ∑ K ∈ s.powerset, p ^ K.card * (1 - p) ^ (s.card - K.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun K hK => ?_
        have hle : K.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hK)
        rw [hcard, Nat.sub_add_comm hle, pow_succ]
        ring
      have h2 :
          ∑ K ∈ s.powerset.image (insert a), p ^ K.card * (1 - p) ^ ((insert a s).card - K.card) =
            p * ∑ K ∈ s.powerset, p ^ K.card * (1 - p) ^ (s.card - K.card) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun K hK => ?_
          have hna : a ∉ K := fun h => ha (Finset.mem_powerset.mp hK h)
          rw [hcard, Finset.card_insert_of_notMem hna, Nat.add_sub_add_right, pow_succ]
          ring
        · intro K₁ hK₁ K₂ hK₂ heq
          have hna1 : a ∉ K₁ := fun h => ha (Finset.mem_powerset.mp hK₁ h)
          have hna2 : a ∉ K₂ := fun h => ha (Finset.mem_powerset.mp hK₂ h)
          have := congrArg (fun X => X.erase a) heq
          simpa [Finset.erase_insert hna1, Finset.erase_insert hna2] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro K hK1 hK2
      rcases Finset.mem_image.mp hK2 with ⟨K', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hK1 (Finset.mem_insert_self a K'))

private lemma sum_weight_inter {N : ℕ} (p : ℝ) (A B : Finset (Fin N)) (hAB : A ⊆ B) :
    ∑ J : Finset (Fin N), (if J ∩ B = A then p ^ J.card * (1 - p) ^ (N - J.card) else 0) =
      p ^ A.card * (1 - p) ^ (B.card - A.card) := by
  rw [← Finset.sum_filter]
  have hbij :
      ∑ J ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun J => J ∩ B = A),
          p ^ J.card * (1 - p) ^ (N - J.card) =
        ∑ K ∈ (Bᶜ : Finset (Fin N)).powerset,
          p ^ A.card * (1 - p) ^ (B.card - A.card) *
            (p ^ K.card * (1 - p) ^ ((Bᶜ : Finset (Fin N)).card - K.card)) := by
    refine Finset.sum_bij (fun J _ => J \ B) ?_ ?_ ?_ ?_
    · intro J _
      rw [Finset.mem_powerset]
      intro x hx
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
    · intro J₁ hJ₁ J₂ hJ₂ heq
      have h1 : J₁ ∩ B = A := (Finset.mem_filter.mp hJ₁).2
      have h2 : J₂ ∩ B = A := (Finset.mem_filter.mp hJ₂).2
      rw [← Finset.sdiff_union_inter J₁ B, ← Finset.sdiff_union_inter J₂ B, h1, h2, heq]
    · intro K hK
      have hKB : Disjoint K B := by
        rw [Finset.disjoint_left]
        intro x hx hB
        exact (Finset.mem_compl.mp (Finset.mem_powerset.mp hK hx)) hB
      refine ⟨A ∪ K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hAB,
          Finset.disjoint_iff_inter_eq_empty.mp hKB, Finset.union_empty]
      · rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hAB,
          Finset.empty_union, hKB.sdiff_eq_left]
    · intro J hJ
      have hJB : J ∩ B = A := (Finset.mem_filter.mp hJ).2
      have hdisj : Disjoint (J \ B) (J ∩ B) := Finset.disjoint_sdiff_inter J B
      have hJcard : J.card = A.card + (J \ B).card := by
        rw [← hJB, add_comm, ← Finset.card_union_of_disjoint hdisj, Finset.sdiff_union_inter]
      have hBc : (Bᶜ : Finset (Fin N)).card + B.card = N := by
        simp [Finset.card_compl_add_card]
      have hAcB : A.card ≤ B.card := Finset.card_le_card hAB
      have hKcard : (J \ B).card ≤ (Bᶜ : Finset (Fin N)).card := by
        refine Finset.card_le_card fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
      have hsub : N - J.card = (B.card - A.card) + ((Bᶜ : Finset (Fin N)).card - (J \ B).card) := by
        omega
      rw [hsub, hJcard, pow_add, pow_add]
      ring
  rw [hbij, ← Finset.mul_sum, sum_powerset_weight, mul_one]

private def mergeVec {N : ℕ} (J : Finset (Fin N)) (eJ : J ≃ Fin J.card)
    (z : Fin N → Bool) (y : Fin J.card → Bool) : Fin N → Bool :=
  fun i => if h : i ∈ J then y (eJ ⟨i, h⟩) else z i

private lemma mergeVec_update {N : ℕ} (J : Finset (Fin N)) (eJ : J ≃ Fin J.card)
    (z : Fin N → Bool) (y : Fin J.card → Bool) (k : Fin J.card) :
    mergeVec J eJ z (flip k y) = flip (eJ.symm k).1 (mergeVec J eJ z y) := by
  ext i
  by_cases hi : i = (eJ.symm k).1
  · subst hi
    have hmem : (eJ.symm k).1 ∈ J := (eJ.symm k).2
    simp only [mergeVec, hmem, ↓reduceDIte, flip_apply_same, Subtype.coe_eta, Equiv.apply_symm_apply]
  · rw [flip_apply_ne hi]
    by_cases hmem : i ∈ J
    · have hkne : eJ ⟨i, hmem⟩ ≠ k := by
        intro heq
        apply hi
        have := congrArg (fun a => (eJ.symm a).1) heq
        simpa using this
      simp only [mergeVec, hmem, ↓reduceDIte, flip_apply_ne hkne]
    · simp only [mergeVec, hmem, ↓reduceDIte]

private lemma expect_mergeVec {N : ℕ} (J : Finset (Fin N)) (eJ : J ≃ Fin J.card)
    (F : (Fin N → Bool) → ℝ) :
    expect (fun z : Fin N → Bool => expect (fun y : Fin J.card → Bool => F (mergeVec J eJ z y))) =
      expect F := by
  let sw : (Fin N → Bool) × (Fin J.card → Bool) ≃ (Fin N → Bool) × (Fin J.card → Bool) :=
    { toFun := fun p => (mergeVec J eJ p.1 p.2, fun k => p.1 (eJ.symm k).1)
      invFun := fun p => (mergeVec J eJ p.1 p.2, fun k => p.1 (eJ.symm k).1)
      left_inv := fun ⟨z, y⟩ => by
        ext i
        · by_cases hi : i ∈ J
          · simp [mergeVec, hi]
          · simp [mergeVec, hi]
        · simp [mergeVec, (eJ.symm i).2]
      right_inv := fun ⟨z, y⟩ => by
        ext i
        · by_cases hi : i ∈ J
          · simp [mergeVec, hi]
          · simp [mergeVec, hi]
        · simp [mergeVec, (eJ.symm i).2] }
  unfold expect
  simp_rw [← Finset.mul_sum]
  rw [← mul_assoc, ← Fintype.sum_prod_type']
  have hre : ∑ p : (Fin N → Bool) × (Fin J.card → Bool), F (mergeVec J eJ p.1 p.2) =
      ∑ p : (Fin N → Bool) × (Fin J.card → Bool), F p.1 := by
    exact Equiv.sum_comp sw (fun p => F p.1)
  rw [hre, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  have h2 : (2 : ℝ) ^ J.card ≠ 0 := by positivity
  field_simp

private lemma fhat_restrict_singleton {N : ℕ} (f : (Fin N → Bool) → Bool)
    (J : Finset (Fin N)) (eJ : J ≃ Fin J.card) (z : Fin N → Bool) (k : Fin J.card) :
    fhat (boolToReal (fun y => f (mergeVec J eJ z y))) {k} =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => S ∩ J = {(eJ.symm k).1}),
        fhat (boolToReal f) S * chi (S \ J) z := by
  have hbool : ∀ y, boolToReal (fun y => f (mergeVec J eJ z y)) y =
      boolToReal f (mergeVec J eJ z y) := fun _ => rfl
  have hexpand :
      fhat (boolToReal (fun y => f (mergeVec J eJ z y))) {k} =
        ∑ S : Finset (Fin N),
          expect (fun y : Fin J.card → Bool =>
            fhat (boolToReal f) S * chi S (mergeVec J eJ z y) * chi {k} y) := by
    unfold fhat
    calc
      expect (fun y => boolToReal (fun y => f (mergeVec J eJ z y)) y * chi {k} y) =
          expect (fun y => (∑ S : Finset (Fin N), fhat (boolToReal f) S * chi S (mergeVec J eJ z y)) * chi {k} y) := by
        congr 1; ext y; rw [hbool y, fourier_expansion (boolToReal f)]
      _ = expect (fun y => ∑ S : Finset (Fin N), fhat (boolToReal f) S * chi S (mergeVec J eJ z y) * chi {k} y) := by
        congr 1; ext y; rw [Finset.sum_mul]
      _ = ∑ S : Finset (Fin N), expect (fun y => fhat (boolToReal f) S * chi S (mergeVec J eJ z y) * chi {k} y) :=
        expect_sum _ _
  rw [hexpand]
  have hsplit : ∀ S : Finset (Fin N), ∀ y : Fin J.card → Bool,
      chi S (mergeVec J eJ z y) =
        chi (S \ J) z * chi ((S ∩ J).attach.image (fun x => eJ ⟨x.1, (Finset.mem_inter.mp x.2).2⟩)) y := by
    intro S y
    have hunion : S = (S \ J) ∪ (S ∩ J) := (Finset.sdiff_union_inter S J).symm
    have hdisj : Disjoint (S \ J) (S ∩ J) := Finset.disjoint_sdiff_inter S J
    unfold chi
    conv_lhs => rw [hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hni : i ∉ J := (Finset.mem_sdiff.mp hi).2
      simp [mergeVec, hni]
    · rw [Finset.prod_image]
      · rw [← Finset.prod_attach (S ∩ J)]
        refine Finset.prod_congr rfl fun x _ => ?_
        have hmem : x.1 ∈ J := (Finset.mem_inter.mp x.2).2
        simp [mergeVec, hmem]
      · intro a _ b _ h
        have h1 := eJ.injective h
        exact Subtype.ext (congrArg (fun x : ↥J => x.1) h1)
  have hterm : ∀ S : Finset (Fin N),
      expect (fun y : Fin J.card → Bool =>
        fhat (boolToReal f) S * chi S (mergeVec J eJ z y) * chi {k} y) =
      if S ∩ J = {(eJ.symm k).1} then fhat (boolToReal f) S * chi (S \ J) z else 0 := by
    intro S
    set T : Finset (Fin J.card) :=
      (S ∩ J).attach.image (fun x => eJ ⟨x.1, (Finset.mem_inter.mp x.2).2⟩)
    calc
      expect (fun y => fhat (boolToReal f) S * chi S (mergeVec J eJ z y) * chi {k} y) =
          expect (fun y => (fhat (boolToReal f) S * chi (S \ J) z) * (chi T y * chi {k} y)) := by
        congr 1; ext y; rw [hsplit S y]; ring
      _ = (fhat (boolToReal f) S * chi (S \ J) z) * expect (fun y => chi T y * chi {k} y) :=
        expect_mul_left _ _
      _ = if T = {k} then fhat (boolToReal f) S * chi (S \ J) z else 0 := by
        rw [expect_chi_mul_chi]; split_ifs <;> ring
      _ = if S ∩ J = {(eJ.symm k).1} then fhat (boolToReal f) S * chi (S \ J) z else 0 := by
        have hiff : T = {k} ↔ S ∩ J = {(eJ.symm k).1} := by
          constructor
          · intro hTk
            ext i
            constructor
            · intro hi
              have hmem : eJ ⟨i, (Finset.mem_inter.mp hi).2⟩ ∈ T :=
                Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
              rw [hTk, Finset.mem_singleton] at hmem
              have := congrArg (fun a => (eJ.symm a).1) hmem
              simpa using this
            · intro hi
              rw [Finset.mem_singleton] at hi
              subst hi
              have hkT : k ∈ T := by rw [hTk]; exact Finset.mem_singleton_self k
              rcases Finset.mem_image.mp hkT with ⟨⟨j, hj⟩, _, hjk⟩
              have hje : j = (eJ.symm k).1 := by
                have := congrArg (fun a => (eJ.symm a).1) hjk
                simpa using this
              rwa [← hje]
          · intro hSJ
            ext j
            simp only [T, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
              Finset.mem_singleton]
            constructor
            · rintro ⟨i, hi, rfl⟩
              rw [hSJ, Finset.mem_singleton] at hi
              subst hi
              simp
            · intro hj
              rw [hj]
              refine ⟨(eJ.symm k).1, ?_, by simp⟩
              rw [hSJ]; exact Finset.mem_singleton_self _
        by_cases hcond : S ∩ J = {(eJ.symm k).1}
        · have hTk : T = {k} := hiff.mpr hcond
          simp [hcond, hTk]
        · have hTk : T ≠ {k} := fun h => hcond (hiff.mp h)
          simp [hcond, hTk]
  rw [Finset.sum_congr rfl fun S _ => hterm S, Finset.sum_filter]

private lemma expect_sq_fhat_restrict {N : ℕ} (f : (Fin N → Bool) → Bool)
    (J : Finset (Fin N)) (eJ : J ≃ Fin J.card) (k : Fin J.card) :
    expect (fun z : Fin N → Bool => (fhat (boolToReal (fun y => f (mergeVec J eJ z y))) {k}) ^ 2) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => S ∩ J = {(eJ.symm k).1}),
        (fhat (boolToReal f) S) ^ 2 := by
  set F : Finset (Finset (Fin N)) :=
    (Finset.univ : Finset (Finset (Fin N))).filter (fun S => S ∩ J = {(eJ.symm k).1})
  simp_rw [fhat_restrict_singleton, sq, Finset.sum_mul, Finset.mul_sum]
  rw [expect_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [expect_sum]
  have hinner : ∀ T ∈ F,
      expect (fun z => fhat (boolToReal f) S * chi (S \ J) z * (fhat (boolToReal f) T * chi (T \ J) z)) =
        if S = T then (fhat (boolToReal f) S) ^ 2 else 0 := by
    intro T hT
    have hSJ : S ∩ J = {(eJ.symm k).1} := (Finset.mem_filter.mp hS).2
    have hTJ : T ∩ J = {(eJ.symm k).1} := (Finset.mem_filter.mp hT).2
    have hinj : S \ J = T \ J ↔ S = T := by
      constructor
      · intro hdiff
        rw [← Finset.sdiff_union_inter S J, ← Finset.sdiff_union_inter T J, hdiff, hSJ, hTJ]
      · intro h; rw [h]
    calc
      expect (fun z => fhat (boolToReal f) S * chi (S \ J) z * (fhat (boolToReal f) T * chi (T \ J) z)) =
          expect (fun z => (fhat (boolToReal f) S * fhat (boolToReal f) T) * (chi (S \ J) z * chi (T \ J) z)) := by
        congr 1; ext z; ring
      _ = (fhat (boolToReal f) S * fhat (boolToReal f) T) * expect (fun z => chi (S \ J) z * chi (T \ J) z) :=
        expect_mul_left _ _
      _ = if S = T then (fhat (boolToReal f) S) ^ 2 else 0 := by
        rw [expect_chi_mul_chi]
        by_cases hST : S = T
        · subst hST; simp [sq]
        · have hne : S \ J ≠ T \ J := fun h => hST (hinj.mp h)
          simp [hST, hne]
  rw [Finset.sum_congr rfl hinner]
  simp [hS, sq]

private lemma posSens_restrict_eq {N : ℕ} (f : (Fin N → Bool) → Bool)
    (J : Finset (Fin N)) (eJ : J ≃ Fin J.card) (z : Fin N → Bool) (y : Fin J.card → Bool) :
    posSens (fun y' => f (mergeVec J eJ z y')) y =
      if f (mergeVec J eJ z y) then 0
      else (J.filter (fun i => f (flip i (mergeVec J eJ z y)) = true)).card := by
  unfold posSens
  dsimp only
  by_cases hf : f (mergeVec J eJ z y) = true
  · simp only [hf, ↓reduceIte]
  · simp only [hf, ↓reduceIte]
    refine Finset.card_bij (fun k _ => (eJ.symm k).1) ?_ ?_ ?_
    · intro k hk
      refine Finset.mem_filter.mpr ⟨(eJ.symm k).2, ?_⟩
      have h := (Finset.mem_filter.mp hk).2
      rwa [mergeVec_update] at h
    · intro k₁ _ k₂ _ heq
      have hsub : eJ.symm k₁ = eJ.symm k₂ := Subtype.ext heq
      exact eJ.symm.injective hsub
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiJ, hfl⟩
      refine ⟨eJ ⟨i, hiJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [mergeVec_update]
      simpa using hfl

private lemma one_sub_inv_two_mul_pow_ge {d : ℕ} (hd : 1 ≤ d) :
    (1 / 3 : ℝ) ≤ (1 - (2 * (d : ℝ))⁻¹) ^ (2 * d - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 : (0 : ℝ) < 1 - (2 * (d : ℝ))⁻¹ := by
    have : (2 : ℝ) ≤ 2 * (d : ℝ) := by linarith only [show (1 : ℝ) ≤ d by exact_mod_cast hd]
    have : (2 * (d : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith only [this]
    linarith only [this]
  have hinv : (1 - (2 * (d : ℝ))⁻¹)⁻¹ = 1 + ((2 * (d : ℝ) - 1)⁻¹) := by
    have hne1 : (2 * (d : ℝ) - 1) ≠ 0 := by linarith only [show (1 : ℝ) ≤ d by exact_mod_cast hd]
    have hne2 : (2 * (d : ℝ)) ≠ 0 := by positivity
    field_simp
    ring
  have hexp_step : (1 - (2 * (d : ℝ))⁻¹)⁻¹ ≤ Real.exp ((2 * (d : ℝ) - 1)⁻¹) := by
    rw [hinv]
    linarith only [Real.add_one_le_exp ((2 * (d : ℝ) - 1)⁻¹)]
  have hpow : ((1 - (2 * (d : ℝ))⁻¹)⁻¹) ^ (2 * d - 1) ≤ Real.exp 1 := by
    calc
      ((1 - (2 * (d : ℝ))⁻¹)⁻¹) ^ (2 * d - 1) ≤
          (Real.exp ((2 * (d : ℝ) - 1)⁻¹)) ^ (2 * d - 1) :=
        pow_le_pow_left₀ (by positivity) hexp_step _
      _ = Real.exp (((2 * d - 1 : ℕ) : ℝ) * (2 * (d : ℝ) - 1)⁻¹) := by
        rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by
        congr 1
        have hcast : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        rw [hcast, mul_inv_cancel₀ (by linarith only [show (1 : ℝ) ≤ d by exact_mod_cast hd])]
  have he3 : Real.exp 1 ≤ 3 := by
    linarith only [Real.exp_one_lt_d9]
  have hle3 : ((1 - (2 * (d : ℝ))⁻¹) ^ (2 * d - 1))⁻¹ ≤ 3 := by
    rw [← inv_pow]
    exact le_trans hpow he3
  have hpow_pos : (0 : ℝ) < (1 - (2 * (d : ℝ))⁻¹) ^ (2 * d - 1) := pow_pos h1 _
  rw [inv_le_iff_one_le_mul₀ hpow_pos] at hle3
  linarith only [hle3]

private lemma dyadic_level_le_posSens {N : ℕ} (f : (Fin N → Bool) → Bool) (d : ℕ) (hd : 1 ≤ d) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => d ≤ S.card ∧ S.card ≤ 2 * d),
        (fhat (boolToReal f) S) ^ 2 ≤
      (6 / Real.sqrt (2 * (d : ℝ))) * expect (fun x => Real.sqrt (posSens f x : ℝ)) := by
  set p : ℝ := (2 * (d : ℝ))⁻¹
  have hp_pos : 0 < p := by positivity
  have hp_le : p ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ 2 * (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith only [this]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [this]
  have h1mp_nn : 0 ≤ 1 - p := by linarith only [hp_le]
  set w : Finset (Fin N) → ℝ := fun J => p ^ J.card * (1 - p) ^ (N - J.card)
  have hw_nn : ∀ J, 0 ≤ w J := fun J => by positivity
  -- Lower bound: sum_J w J * E_{z, y}[√posSens_restrict] >= sum_S |S| p (1-p)^{|S|-1} fhat(S)^2
  have hper_J : ∀ J : Finset (Fin N),
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => (S ∩ J).card = 1),
          (fhat (boolToReal f) S) ^ 2 ≤
        expect (fun x => Real.sqrt ((if f x then 0
          else (J.filter (fun i => f (flip i x) = true)).card : ℕ) : ℝ)) := by
    intro J
    let eJ : J ≃ Fin J.card := Fintype.equivFinOfCardEq (Fintype.card_coe J)
    have h1 : ∀ z : Fin N → Bool,
        ∑ k : Fin J.card, (fhat (boolToReal (fun y => f (mergeVec J eJ z y))) {k}) ^ 2 ≤
          expect (fun y => Real.sqrt (posSens (fun y' => f (mergeVec J eJ z y')) y : ℝ)) :=
      fun z => level1_le_posSens (fun y => f (mergeVec J eJ z y))
    have h2 := expect_mono h1
    rw [expect_sum] at h2
    simp_rw [expect_sq_fhat_restrict, posSens_restrict_eq] at h2
    have hmerge := expect_mergeVec J eJ (fun x => Real.sqrt ((if f x then 0
      else (J.filter (fun i => f (flip i x) = true)).card : ℕ) : ℝ))
    rw [hmerge] at h2
    have hlhs :
        ∑ k : Fin J.card,
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => S ∩ J = {(eJ.symm k).1}),
            (fhat (boolToReal f) S) ^ 2 =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => (S ∩ J).card = 1),
          (fhat (boolToReal f) S) ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hc : (S ∩ J).card = 1
      · simp only [hc, ↓reduceIte]
        rcases Finset.card_eq_one.mp hc with ⟨i, hi⟩
        have hiJ : i ∈ J := (Finset.mem_inter.mp (by rw [hi]; exact Finset.mem_singleton_self i)).2
        have huniq : ∀ k : Fin J.card, S ∩ J = {(eJ.symm k).1} ↔ k = eJ ⟨i, hiJ⟩ := by
          intro k
          rw [hi, Finset.singleton_inj]
          constructor
          · intro h; apply eJ.symm.injective; exact Subtype.ext (by simpa using h.symm)
          · intro h; subst h; simp
        simp_rw [huniq]
        simp
      · simp only [hc, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs with h
        · exfalso; apply hc; rw [h]; simp
        · rfl
    rwa [hlhs] at h2
  -- Weight and sum over J
  have hweighted :
      ∑ J : Finset (Fin N), w J *
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => (S ∩ J).card = 1),
          (fhat (boolToReal f) S) ^ 2 ≤
      ∑ J : Finset (Fin N), w J *
        expect (fun x => Real.sqrt ((if f x then 0
          else (J.filter (fun i => f (flip i x) = true)).card : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (hper_J J) (hw_nn J)
  -- Evaluate LHS
  have hlhs_eval :
      ∑ J : Finset (Fin N), w J *
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => (S ∩ J).card = 1),
          (fhat (boolToReal f) S) ^ 2 =
      ∑ S : Finset (Fin N), (S.card : ℝ) * p * (1 - p) ^ (S.card - 1) * (fhat (boolToReal f) S) ^ 2 := by
    simp_rw [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hcard1 : ∀ J : Finset (Fin N),
        (if (S ∩ J).card = 1 then w J * (fhat (boolToReal f) S) ^ 2 else 0) =
          (∑ i ∈ S, if J ∩ S = {i} then w J else 0) * (fhat (boolToReal f) S) ^ 2 := by
      intro J
      by_cases hc : (S ∩ J).card = 1
      · simp only [hc, ↓reduceIte]
        rcases Finset.card_eq_one.mp hc with ⟨i₀, hi₀⟩
        have hi₀S : i₀ ∈ S := (Finset.mem_inter.mp (by rw [hi₀]; exact Finset.mem_singleton_self i₀)).1
        have hsum_i : (∑ i ∈ S, if J ∩ S = {i} then w J else 0) = w J := by
          have : ∀ i ∈ S, (if J ∩ S = {i} then w J else 0) = if i = i₀ then w J else 0 := by
            intro i _
            have heq : J ∩ S = {i₀} := by rw [Finset.inter_comm, hi₀]
            rw [heq]
            by_cases h : i = i₀
            · subst h; simp
            · have hne : ({i₀} : Finset (Fin N)) ≠ {i} := by
                intro he; exact h (Finset.singleton_injective he).symm
              simp [h, hne]
          rw [Finset.sum_congr rfl this]
          simp [hi₀S]
        rw [hsum_i]
      · simp only [hc, ↓reduceIte]
        have hzero : (∑ i ∈ S, if J ∩ S = {i} then w J else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          split_ifs with h
          · exfalso; apply hc; rw [Finset.inter_comm, h]; simp
          · rfl
        rw [hzero, zero_mul]
    simp_rw [hcard1, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    have hinner : ∀ i ∈ S,
        ∑ J : Finset (Fin N), (if J ∩ S = {i} then w J else 0) = p * (1 - p) ^ (S.card - 1) := by
      intro i hi
      simpa [w] using sum_weight_inter p {i} S (Finset.singleton_subset_iff.mpr hi)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    ring
  -- Upper bound RHS via Cauchy-Schwarz per x
  have hrhs_le :
      ∑ J : Finset (Fin N), w J *
        expect (fun x => Real.sqrt ((if f x then 0
          else (J.filter (fun i => f (flip i x) = true)).card : ℕ) : ℝ)) ≤
      Real.sqrt p * expect (fun x => Real.sqrt (posSens f x : ℝ)) := by
    simp_rw [← expect_mul_left]
    rw [← expect_sum]
    refine expect_mono fun x => ?_
    set sJ : Finset (Fin N) → ℝ := fun J =>
      ((if f x then 0 else (J.filter (fun i => f (flip i x) = true)).card : ℕ) : ℝ)
    have hsJ_nn : ∀ J, 0 ≤ sJ J := fun J => Nat.cast_nonneg _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Finset (Fin N)))
      (fun J => Real.sqrt (w J)) (fun J => Real.sqrt (w J) * Real.sqrt (sJ J))
    have hsum_w : ∑ J : Finset (Fin N), (Real.sqrt (w J)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hw_nn _)]
      simpa [w] using sum_weight_inter (N := N) p ∅ ∅ (Finset.Subset.refl ∅)
    have hsum_ws : ∑ J : Finset (Fin N), (Real.sqrt (w J) * Real.sqrt (sJ J)) ^ 2 =
        p * (posSens f x : ℝ) := by
      simp_rw [mul_pow, Real.sq_sqrt (hw_nn _), Real.sq_sqrt (hsJ_nn _)]
      unfold posSens
      cases hx : f x
      · simp only [sJ, hx, Bool.false_eq_true, ↓reduceIte]
        have hcard_eq : ∀ J : Finset (Fin N),
            ((J.filter (fun i => f (flip i x) = true)).card : ℝ) =
              ∑ i : Fin N, if f (flip i x) = true then (if J ∩ {i} = {i} then (1 : ℝ) else 0) else 0 := by
          intro J
          have hfeq : J.filter (fun i => f (flip i x) = true) =
              Finset.univ.filter (fun i => f (flip i x) = true ∧ J ∩ {i} = {i}) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hiJ, hfl⟩
              refine ⟨hfl, ?_⟩
              ext j; simp only [Finset.mem_inter, Finset.mem_singleton]
              constructor
              · exact fun h => h.2
              · rintro rfl; exact ⟨hiJ, rfl⟩
            · rintro ⟨hfl, hcap⟩
              have hiJ : i ∈ J := by
                have := Finset.ext_iff.mp hcap i
                exact (Finset.mem_inter.mp (this.mpr (Finset.mem_singleton_self i))).1
              exact ⟨hiJ, hfl⟩
          rw [hfeq, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h1 : f (flip i x) = true <;> by_cases h2 : J ∩ {i} = {i} <;> simp [h1, h2]
        have hrewrite :
            ∑ J : Finset (Fin N), w J * ((J.filter (fun i => f (flip i x) = true)).card : ℝ) =
              ∑ J : Finset (Fin N), ∑ i : Fin N,
                w J * (if f (flip i x) = true then (if J ∩ {i} = {i} then (1 : ℝ) else 0) else 0) := by
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [hcard_eq J, Finset.mul_sum]
        rw [hrewrite, Finset.sum_comm]
        have hper_i : ∀ i : Fin N,
            ∑ J : Finset (Fin N),
              w J * (if f (flip i x) = true then (if J ∩ {i} = {i} then (1 : ℝ) else 0) else 0) =
            if f (flip i x) = true then p else 0 := by
          intro i
          by_cases hfl : f (flip i x) = true
          · simp only [hfl, ↓reduceIte, mul_ite, mul_one, mul_zero]
            simpa [w] using sum_weight_inter (N := N) p {i} {i} (Finset.Subset.refl _)
          · simp [hfl]
        simp_rw [hper_i]
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      · simp [sJ, hx]
    have hprod_eq :
        ∑ J : Finset (Fin N), Real.sqrt (w J) * (Real.sqrt (w J) * Real.sqrt (sJ J)) =
          ∑ J : Finset (Fin N), w J * Real.sqrt (sJ J) := by
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn J)]
    rw [hprod_eq, hsum_w, hsum_ws, one_mul] at hcs
    rw [← Real.sqrt_mul hp_pos.le]
    exact Real.le_sqrt_of_sq_le hcs
  -- Combine LHS lower bound and RHS upper bound
  have hcomb :
      ∑ S : Finset (Fin N), (S.card : ℝ) * p * (1 - p) ^ (S.card - 1) * (fhat (boolToReal f) S) ^ 2 ≤
        Real.sqrt p * expect (fun x => Real.sqrt (posSens f x : ℝ)) := by
    linarith only [hweighted, hlhs_eval, hrhs_le]
  have hsub :
      (1 / 6 : ℝ) *
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => d ≤ S.card ∧ S.card ≤ 2 * d),
          (fhat (boolToReal f) S) ^ 2 ≤
      ∑ S : Finset (Fin N), (S.card : ℝ) * p * (1 - p) ^ (S.card - 1) * (fhat (boolToReal f) S) ^ 2 := by
    rw [Finset.mul_sum]
    calc
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => d ≤ S.card ∧ S.card ≤ 2 * d),
          (1 / 6 : ℝ) * (fhat (boolToReal f) S) ^ 2 ≤
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => d ≤ S.card ∧ S.card ≤ 2 * d),
          (S.card : ℝ) * p * (1 - p) ^ (S.card - 1) * (fhat (boolToReal f) S) ^ 2 := by
        refine Finset.sum_le_sum fun S hS => ?_
        rcases (Finset.mem_filter.mp hS).2 with ⟨hdS, hS2d⟩
        have hSp : (1 / 2 : ℝ) ≤ (S.card : ℝ) * p := by
          have hdR : (d : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hdS
          have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
          simp only [p]
          rw [show (S.card : ℝ) * (2 * (d : ℝ))⁻¹ = (S.card : ℝ) / (2 * (d : ℝ)) by ring,
            div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
          nlinarith only [hdR]
        have hpow_le : (1 - p) ^ (2 * d - 1) ≤ (1 - p) ^ (S.card - 1) :=
          pow_le_pow_of_le_one h1mp_nn (by linarith only [hp_pos]) (Nat.sub_le_sub_right hS2d 1)
        have hpow_ge : (1 / 3 : ℝ) ≤ (1 - p) ^ (2 * d - 1) := one_sub_inv_two_mul_pow_ge hd
        have hcoeff : (1 / 6 : ℝ) ≤ (S.card : ℝ) * p * (1 - p) ^ (S.card - 1) := by
          nlinarith only [hSp, hpow_le, hpow_ge]
        exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ ≤ ∑ S : Finset (Fin N),
          (S.card : ℝ) * p * (1 - p) ^ (S.card - 1) * (fhat (boolToReal f) S) ^ 2 := by
        refine Finset.sum_le_univ_sum_of_nonneg fun S => by positivity
  have hsqrtp : Real.sqrt p = (Real.sqrt (2 * (d : ℝ)))⁻¹ := by
    simp only [p, Real.sqrt_inv]
  have hfinal := le_trans hsub hcomb
  rw [hsqrtp] at hfinal
  have h6 : (6 : ℝ) / Real.sqrt (2 * (d : ℝ)) = 6 * (Real.sqrt (2 * (d : ℝ)))⁻¹ := by
    rw [div_eq_mul_inv]
  rw [h6]
  linarith only [hfinal]

private lemma geom_sum_inv_sqrt_two (K : ℕ) :
    ∑ k ∈ Finset.range K, ((Real.sqrt 2)⁻¹) ^ k ≤ 4 := by
  have hlt : (Real.sqrt 2)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    exact this
  have hnn : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by positivity
  have hgs := geom_sum_eq (ne_of_lt hlt) K
  rw [hgs]
  have hnum : 1 - ((Real.sqrt 2)⁻¹) ^ K ≤ 1 := by
    have : 0 ≤ ((Real.sqrt 2)⁻¹) ^ K := pow_nonneg hnn K
    linarith only [this]
  have hden_pos : 0 < 1 - (Real.sqrt 2)⁻¹ := by linarith only [hlt]
  have hden_ge : (1 / 4 : ℝ) ≤ 1 - (Real.sqrt 2)⁻¹ := by
    have hsq2 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hinv : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith only [hsq2]
    linarith only [hinv]
  have hrewrite :
      (((Real.sqrt 2)⁻¹) ^ K - 1) / ((Real.sqrt 2)⁻¹ - 1) =
        (1 - ((Real.sqrt 2)⁻¹) ^ K) / (1 - (Real.sqrt 2)⁻¹) := by
    rw [← neg_div_neg_eq]
    congr 1 <;> ring
  rw [hrewrite, div_le_iff₀ hden_pos]
  nlinarith only [hnum, hden_ge]

private lemma high_weight_le_posSens {N : ℕ} (f : (Fin N → Bool) → Bool) (d : ℕ) (hd : 1 ≤ d) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => d ≤ S.card),
        (fhat (boolToReal f) S) ^ 2 ≤
      (24 / Real.sqrt (d : ℝ)) * expect (fun x => Real.sqrt (posSens f x : ℝ)) := by
  have hcover :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => d ≤ S.card),
          (fhat (boolToReal f) S) ^ 2 ≤
        ∑ k ∈ Finset.range (N + 1),
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter
            (fun S => d * 2 ^ k ≤ S.card ∧ S.card ≤ 2 * (d * 2 ^ k)),
            (fhat (boolToReal f) S) ^ 2 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hS : d ≤ S.card
    · simp only [hS, ↓reduceIte]
      set k : ℕ := Nat.log 2 (S.card / d)
      have hdiv_pos : 1 ≤ S.card / d := Nat.div_pos hS (by omega)
      have hk_le : 2 ^ k ≤ S.card / d := Nat.pow_log_le_self 2 (by omega)
      have hk_gt : S.card / d < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (S.card / d)
      have hlo : d * 2 ^ k ≤ S.card := by
        calc
          d * 2 ^ k ≤ d * (S.card / d) := Nat.mul_le_mul_left d hk_le
          _ ≤ S.card := Nat.mul_div_le S.card d
      have hhi : S.card ≤ 2 * (d * 2 ^ k) := by
        have h1 : S.card < d * 2 ^ (k + 1) := by
          have := Nat.lt_mul_of_div_lt hk_gt (by omega : 0 < d)
          linarith only [this]
        have h2 : d * 2 ^ (k + 1) = 2 * (d * 2 ^ k) := by rw [pow_succ]; ring
        omega
      have hk_lt : k < N + 1 := by
        have hSN : S.card ≤ N := by
          simpa [Fintype.card_fin] using Finset.card_le_univ S
        have h2k : k < 2 ^ k := Nat.lt_two_pow_self
        have h2k_le : 2 ^ k ≤ S.card := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hlo
        omega
      have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr hk_lt
      calc
        (fhat (boolToReal f) S) ^ 2 =
            (if d * 2 ^ k ≤ S.card ∧ S.card ≤ 2 * (d * 2 ^ k) then (fhat (boolToReal f) S) ^ 2 else 0) := by
          simp [hlo, hhi]
        _ ≤ ∑ j ∈ Finset.range (N + 1),
            if d * 2 ^ j ≤ S.card ∧ S.card ≤ 2 * (d * 2 ^ j) then (fhat (boolToReal f) S) ^ 2 else 0 :=
          Finset.single_le_sum
            (f := fun j => if d * 2 ^ j ≤ S.card ∧ S.card ≤ 2 * (d * 2 ^ j) then (fhat (boolToReal f) S) ^ 2 else 0)
            (fun j _ => by split_ifs <;> positivity) hmem
    · simp only [hS, ↓reduceIte]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  have hsum_le :
      ∑ k ∈ Finset.range (N + 1),
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter
          (fun S => d * 2 ^ k ≤ S.card ∧ S.card ≤ 2 * (d * 2 ^ k)),
          (fhat (boolToReal f) S) ^ 2 ≤
      ∑ k ∈ Finset.range (N + 1),
        (6 / Real.sqrt (2 * ((d * 2 ^ k : ℕ) : ℝ))) * expect (fun x => Real.sqrt (posSens f x : ℝ)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact dyadic_level_le_posSens f (d * 2 ^ k) (Nat.mul_pos hd (pow_pos (by norm_num) k))
  have hterm_le : ∀ k : ℕ,
      6 / Real.sqrt (2 * ((d * 2 ^ k : ℕ) : ℝ)) ≤
        (6 / Real.sqrt (d : ℝ)) * ((Real.sqrt 2)⁻¹) ^ k := by
    intro k
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hsqrt_pow : Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
    have h1 : Real.sqrt (2 * ((d * 2 ^ k : ℕ) : ℝ)) =
        Real.sqrt 2 * Real.sqrt (d : ℝ) * (Real.sqrt 2) ^ k := by
      push_cast
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul hd_pos.le, hsqrt_pow, mul_assoc]
    rw [h1]
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hinv_pow : ((Real.sqrt 2)⁻¹) ^ k = ((Real.sqrt 2) ^ k)⁻¹ := inv_pow _ k
    rw [hinv_pow, div_eq_mul_inv, div_eq_mul_inv]
    have hpos_prod : 0 < Real.sqrt (d : ℝ) * (Real.sqrt 2) ^ k := by positivity
    have hden_le : Real.sqrt (d : ℝ) * (Real.sqrt 2) ^ k ≤
        Real.sqrt 2 * Real.sqrt (d : ℝ) * (Real.sqrt 2) ^ k := by
      nlinarith only [hsq2, hpos_prod]
    have hinv_le : (Real.sqrt 2 * Real.sqrt (d : ℝ) * (Real.sqrt 2) ^ k)⁻¹ ≤
        (Real.sqrt (d : ℝ))⁻¹ * ((Real.sqrt 2) ^ k)⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ hpos_prod hden_le
    calc
      6 * (Real.sqrt 2 * Real.sqrt (d : ℝ) * (Real.sqrt 2) ^ k)⁻¹ ≤
          6 * ((Real.sqrt (d : ℝ))⁻¹ * ((Real.sqrt 2) ^ k)⁻¹) := by
        nlinarith only [hinv_le]
      _ = 6 * (Real.sqrt (d : ℝ))⁻¹ * ((Real.sqrt 2) ^ k)⁻¹ := by ring
  have hE_nn : 0 ≤ expect (fun x => Real.sqrt (posSens f x : ℝ)) :=
    expect_nonneg fun x => Real.sqrt_nonneg _
  calc
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => d ≤ S.card), (fhat (boolToReal f) S) ^ 2 ≤
        ∑ k ∈ Finset.range (N + 1),
          (6 / Real.sqrt (2 * ((d * 2 ^ k : ℕ) : ℝ))) * expect (fun x => Real.sqrt (posSens f x : ℝ)) :=
      le_trans hcover hsum_le
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          ((6 / Real.sqrt (d : ℝ)) * ((Real.sqrt 2)⁻¹) ^ k) *
            expect (fun x => Real.sqrt (posSens f x : ℝ)) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hterm_le k) hE_nn
    _ = (6 / Real.sqrt (d : ℝ)) * (∑ k ∈ Finset.range (N + 1), ((Real.sqrt 2)⁻¹) ^ k) *
          expect (fun x => Real.sqrt (posSens f x : ℝ)) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (6 / Real.sqrt (d : ℝ)) * 4 * expect (fun x => Real.sqrt (posSens f x : ℝ)) := by
      have h6d : 0 ≤ 6 / Real.sqrt (d : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (geom_sum_inv_sqrt_two (N + 1)) h6d) hE_nn
    _ = (24 / Real.sqrt (d : ℝ)) * expect (fun x => Real.sqrt (posSens f x : ℝ)) := by ring

/- ### Section 4: SimpleGraph (Fin n) <-> Bool cube and S_n-symmetry -/

private abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private lemma card_Edge (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  let e : Edge n ≃ Σ b : Fin n, Fin b.1 :=
    { toFun := fun ⟨⟨a, b⟩, hab⟩ => ⟨b, ⟨a.1, hab⟩⟩
      invFun := fun ⟨b, a⟩ => ⟨⟨⟨a.1, lt_trans a.2 b.2⟩, b⟩, a.2⟩
      left_inv := fun ⟨⟨a, b⟩, hab⟩ => by ext <;> rfl
      right_inv := fun ⟨b, a⟩ => by rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : ∑ b : Fin n, b.1 = ∑ k ∈ Finset.range n, k :=
    Fin.sum_univ_eq_sum_range (fun k => k) n
  rw [hsum, Finset.sum_range_id, Nat.choose_two_right]

private noncomputable def eEdge (n : ℕ) : Edge n ≃ Fin (n.choose 2) :=
  Fintype.equivFinOfCardEq (card_Edge n)

private noncomputable def graphEquiv (n : ℕ) :
    SimpleGraph (Fin n) ≃ (Fin (n.choose 2) → Bool) where
  toFun G k := decide (G.Adj ((eEdge n).symm k).1.1 ((eEdge n).symm k).1.2)
  invFun x :=
    { Adj := fun u v =>
        if h : u < v then x (eEdge n ⟨(u, v), h⟩) = true
        else if h' : v < u then x (eEdge n ⟨(v, u), h'⟩) = true
        else False
      symm := ⟨by
        intro u v huv
        by_cases h1 : u < v
        · have h2 : ¬v < u := not_lt.mpr (le_of_lt h1)
          simp only [h1, ↓reduceDIte] at huv
          simp only [h2, ↓reduceDIte, h1, huv]
        · by_cases h2 : v < u
          · simp only [h1, ↓reduceDIte, h2] at huv
            simp only [h2, ↓reduceDIte, huv]
          · simp [h1, h2] at huv⟩
      loopless := ⟨by
        intro u hu
        simp at hu⟩ }
  left_inv G := by
    ext u v
    dsimp only
    by_cases h1 : u < v
    · simp only [h1, ↓reduceDIte, Equiv.symm_apply_apply, decide_eq_true_eq]
    · by_cases h2 : v < u
      · simp only [h1, ↓reduceDIte, h2, Equiv.symm_apply_apply, decide_eq_true_eq]
        exact G.adj_comm v u
      · have heq : u = v := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        subst heq
        simp [G.loopless.irrefl u]
  right_inv x := by
    ext k
    dsimp only
    have hlt : ((eEdge n).symm k).1.1 < ((eEdge n).symm k).1.2 := ((eEdge n).symm k).2
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [dif_pos hlt]
    have hmk : (⟨(((eEdge n).symm k).1.1, ((eEdge n).symm k).1.2), hlt⟩ : Edge n) = (eEdge n).symm k :=
      rfl
    rw [hmk, Equiv.apply_symm_apply]

private noncomputable def flipGraph {n : ℕ} (G : SimpleGraph (Fin n)) (k : Fin (n.choose 2)) :
    SimpleGraph (Fin n) :=
  (graphEquiv n).symm (flip k (graphEquiv n G))

private lemma flipGraph_adj_iff {n : ℕ} (G : SimpleGraph (Fin n)) (k : Fin (n.choose 2))
    (u v : Fin n) :
    ¬ (G.Adj u v ↔ (flipGraph G k).Adj u v) ↔
      (u = ((eEdge n).symm k).1.1 ∧ v = ((eEdge n).symm k).1.2) ∨
      (u = ((eEdge n).symm k).1.2 ∧ v = ((eEdge n).symm k).1.1) := by
  set a := ((eEdge n).symm k).1.1
  set b := ((eEdge n).symm k).1.2
  have hab : a < b := ((eEdge n).symm k).2
  have hk_eq : ∀ (x y : Fin n) (hxy : x < y), eEdge n ⟨(x, y), hxy⟩ = k ↔ x = a ∧ y = b := by
    intro x y hxy
    constructor
    · intro he
      have h1 : (⟨(x, y), hxy⟩ : Edge n) = (eEdge n).symm k := by
        rw [← he, Equiv.symm_apply_apply]
      have h2 := congrArg (fun p : Edge n => p.1) h1
      exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
    · rintro ⟨rfl, rfl⟩
      exact Equiv.apply_symm_apply (eEdge n) k
  by_cases huv : u < v
  · have hG : G.Adj u v ↔ graphEquiv n G (eEdge n ⟨(u, v), huv⟩) = true := by
      simp [graphEquiv]
    have hF : (flipGraph G k).Adj u v ↔ flip k (graphEquiv n G) (eEdge n ⟨(u, v), huv⟩) = true := by
      simp [flipGraph, graphEquiv, huv]
    rw [hG, hF]
    by_cases he : eEdge n ⟨(u, v), huv⟩ = k
    · have ⟨hu, hv⟩ := (hk_eq u v huv).mp he
      rw [he, flip_apply_same]
      cases graphEquiv n G k <;> simp [hu, hv]
    · rw [flip_apply_ne he]
      have hne1 : ¬(u = a ∧ v = b) := fun h => he ((hk_eq u v huv).mpr h)
      have hne2 : ¬(u = b ∧ v = a) := by
        rintro ⟨rfl, rfl⟩; exact lt_asymm huv hab
      simp [hne1, hne2]
  · by_cases hvu : v < u
    · have hG : G.Adj u v ↔ graphEquiv n G (eEdge n ⟨(v, u), hvu⟩) = true := by
        rw [G.adj_comm]; simp [graphEquiv]
      have hF : (flipGraph G k).Adj u v ↔ flip k (graphEquiv n G) (eEdge n ⟨(v, u), hvu⟩) = true := by
        simp [flipGraph, graphEquiv, huv, hvu]
      rw [hG, hF]
      by_cases he : eEdge n ⟨(v, u), hvu⟩ = k
      · have ⟨hv, hu⟩ := (hk_eq v u hvu).mp he
        rw [he, flip_apply_same]
        cases graphEquiv n G k <;> simp [hu, hv]
      · rw [flip_apply_ne he]
        have hne1 : ¬(u = a ∧ v = b) := by
          rintro ⟨rfl, rfl⟩; exact lt_asymm hvu hab
        have hne2 : ¬(u = b ∧ v = a) := fun ⟨hu, hv⟩ => he ((hk_eq v u hvu).mpr ⟨hv, hu⟩)
        simp [hne1, hne2]
    · have heq : u = v := le_antisymm (not_lt.mp hvu) (not_lt.mp huv)
      subst heq
      have hne : a ≠ b := ne_of_lt hab
      have h1 : ¬G.Adj u u := G.loopless.irrefl u
      have h2 : ¬(flipGraph G k).Adj u u := (flipGraph G k).loopless.irrefl u
      simp only [h1, h2, iff_self, not_true_eq_false, false_iff, not_or, not_and]
      exact ⟨fun hu hu' => hne (hu.symm.trans hu'), fun hu hu' => hne (hu'.symm.trans hu)⟩

private def permGraph {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    SimpleGraph (Fin n) ≃ SimpleGraph (Fin n) where
  toFun G := G.comap σ
  invFun G := G.comap σ.symm
  left_inv G := by ext u v; simp [SimpleGraph.comap]
  right_inv G := by ext u v; simp [SimpleGraph.comap]

private def permEdgeRaw {n : ℕ} (σ : Equiv.Perm (Fin n)) : Edge n → Edge n :=
  fun ⟨⟨a, b⟩, hab⟩ =>
    if h : σ a < σ b then ⟨(σ a, σ b), h⟩
    else ⟨(σ b, σ a), lt_of_le_of_ne (not_lt.mp h) (fun heq => ne_of_lt hab (σ.injective heq.symm))⟩

private lemma permEdgeRaw_symm_left {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    permEdgeRaw σ.symm (permEdgeRaw σ e) = e := by
  rcases e with ⟨⟨a, b⟩, hab⟩
  dsimp only [permEdgeRaw]
  split_ifs with h1 h2 h3
  · ext <;> simp
  · exfalso; apply h2; simpa using hab
  · exfalso; have : b < a := by simpa using h3
    exact lt_asymm hab this
  · ext <;> simp

private lemma permEdgeRaw_symm_right {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    permEdgeRaw σ (permEdgeRaw σ.symm e) = e := by
  simpa using permEdgeRaw_symm_left σ.symm e

private def permEdgeRawEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Edge n ≃ Edge n where
  toFun := permEdgeRaw σ
  invFun := permEdgeRaw σ.symm
  left_inv := permEdgeRaw_symm_left σ
  right_inv := permEdgeRaw_symm_right σ

private noncomputable def permEdge {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Fin (n.choose 2) ≃ Fin (n.choose 2) :=
  ((eEdge n).symm.trans (permEdgeRawEquiv σ)).trans (eEdge n)

private lemma permEdgeRaw_endpoints {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    ((permEdgeRaw σ e).1.1 = σ e.1.1 ∧ (permEdgeRaw σ e).1.2 = σ e.1.2) ∨
    ((permEdgeRaw σ e).1.1 = σ e.1.2 ∧ (permEdgeRaw σ e).1.2 = σ e.1.1) := by
  rcases e with ⟨⟨a, b⟩, hab⟩
  dsimp only [permEdgeRaw]
  split_ifs <;> simp

private lemma permGraph_flipGraph {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n))
    (k : Fin (n.choose 2)) :
    (flipGraph G (permEdge σ k)).comap σ = flipGraph (G.comap σ) k := by
  ext u v
  have hiff1 := flipGraph_adj_iff G (permEdge σ k) (σ u) (σ v)
  have hiff2 := flipGraph_adj_iff (G.comap σ) k u v
  have hraw : (eEdge n).symm (permEdge σ k) = permEdgeRaw σ ((eEdge n).symm k) := by
    simp [permEdge, permEdgeRawEquiv]
  have hpe := permEdgeRaw_endpoints σ ((eEdge n).symm k)
  rw [← hraw] at hpe
  have hsame :
      ((σ u = ((eEdge n).symm (permEdge σ k)).1.1 ∧ σ v = ((eEdge n).symm (permEdge σ k)).1.2) ∨
       (σ u = ((eEdge n).symm (permEdge σ k)).1.2 ∧ σ v = ((eEdge n).symm (permEdge σ k)).1.1)) ↔
      ((u = ((eEdge n).symm k).1.1 ∧ v = ((eEdge n).symm k).1.2) ∨
       (u = ((eEdge n).symm k).1.2 ∧ v = ((eEdge n).symm k).1.1)) := by
    rcases hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; simp only [σ.injective.eq_iff]
    · rw [h1, h2]; simp only [σ.injective.eq_iff]; exact or_comm
  have hdiff :
      ¬ (G.Adj (σ u) (σ v) ↔ (flipGraph G (permEdge σ k)).Adj (σ u) (σ v)) ↔
      ¬ ((G.comap σ).Adj u v ↔ (flipGraph (G.comap σ) k).Adj u v) :=
    Iff.trans hiff1 (Iff.trans hsame hiff2.symm)
  change (flipGraph G (permEdge σ k)).Adj (σ u) (σ v) ↔ (flipGraph (G.comap σ) k).Adj u v
  have hcom : (G.comap σ).Adj u v ↔ G.Adj (σ u) (σ v) := Iff.rfl
  rw [hcom] at hdiff
  by_cases hG : G.Adj (σ u) (σ v)
  · simp only [hG, true_iff] at hdiff
    exact not_iff_not.mp hdiff
  · simp only [hG, false_iff, not_not] at hdiff
    exact hdiff

private lemma exists_perm_map_edge {n : ℕ} (k₁ k₂ : Fin (n.choose 2)) :
    ∃ σ : Equiv.Perm (Fin n), permEdge σ k₂ = k₁ := by
  set a₁ := ((eEdge n).symm k₁).1.1
  set b₁ := ((eEdge n).symm k₁).1.2
  set a₂ := ((eEdge n).symm k₂).1.1
  set b₂ := ((eEdge n).symm k₂).1.2
  have h1 : a₁ < b₁ := ((eEdge n).symm k₁).2
  have h2 : a₂ < b₂ := ((eEdge n).symm k₂).2
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap a₂ a₁
  have hσ₁_a : σ₁ a₂ = a₁ := Equiv.swap_apply_left a₂ a₁
  have hσ₁_b : σ₁ b₂ ≠ a₁ := by
    intro h
    have : b₂ = a₂ := σ₁.injective (h.trans hσ₁_a.symm)
    exact ne_of_lt h2 this.symm
  let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ b₂) b₁
  let σ : Equiv.Perm (Fin n) := σ₁.trans σ₂
  have hσ_a : σ a₂ = a₁ := by
    change σ₂ (σ₁ a₂) = a₁
    rw [hσ₁_a]
    exact Equiv.swap_apply_of_ne_of_ne hσ₁_b.symm (ne_of_lt h1)
  have hσ_b : σ b₂ = b₁ := by
    change σ₂ (σ₁ b₂) = b₁
    exact Equiv.swap_apply_left (σ₁ b₂) b₁
  refine ⟨σ, ?_⟩
  apply (eEdge n).symm.injective
  have hraw : (eEdge n).symm (permEdge σ k₂) = permEdgeRaw σ ((eEdge n).symm k₂) := by
    simp [permEdge, permEdgeRawEquiv]
  rw [hraw]
  rcases hk₂ : (eEdge n).symm k₂ with ⟨⟨u₂, v₂⟩, huv₂⟩
  have hu2 : u₂ = a₂ := (congrArg (fun x : Edge n => x.1.1) hk₂).symm
  have hv2 : v₂ = b₂ := (congrArg (fun x : Edge n => x.1.2) hk₂).symm
  subst hu2; subst hv2
  dsimp only [permEdgeRaw]
  have hlt : σ a₂ < σ b₂ := by rw [hσ_a, hσ_b]; exact h1
  rw [dif_pos hlt]
  exact Subtype.ext (Prod.ext hσ_a hσ_b)

private def IsSymmFamily {n : ℕ} (F : Finset (SimpleGraph (Fin n))) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)), G ∈ F ↔ G.comap σ ∈ F

private noncomputable def familyBool {n : ℕ} (F : Finset (SimpleGraph (Fin n))) :
    (Fin (n.choose 2) → Bool) → Bool :=
  fun x => decide ((graphEquiv n).symm x ∈ F)

private noncomputable def graphPosSens {n : ℕ} (F : Finset (SimpleGraph (Fin n)))
    (G : SimpleGraph (Fin n)) : ℕ :=
  posSens (familyBool F) (graphEquiv n G)

private lemma graphPosSens_eq {n : ℕ} (F : Finset (SimpleGraph (Fin n))) (G : SimpleGraph (Fin n)) :
    graphPosSens F G =
      if G ∈ F then 0
      else ((Finset.univ : Finset (Fin (n.choose 2))).filter (fun k => flipGraph G k ∈ F)).card := by
  unfold graphPosSens posSens familyBool flipGraph
  simp only [Equiv.symm_apply_apply, decide_eq_true_eq]

private lemma graphPosSens_comap {n : ℕ} {F : Finset (SimpleGraph (Fin n))} (hF : IsSymmFamily F)
    (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    graphPosSens F (G.comap σ) = graphPosSens F G := by
  rw [graphPosSens_eq, graphPosSens_eq]
  by_cases hG : G ∈ F
  · have hGc : G.comap σ ∈ F := (hF σ G).mp hG
    simp [hG, hGc]
  · have hGc : G.comap σ ∉ F := fun h => hG ((hF σ G).mpr h)
    simp only [hG, hGc, ↓reduceIte]
    refine Finset.card_bij (fun k _ => permEdge σ k) ?_ ?_ ?_
    · intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hmem : flipGraph (G.comap σ) k ∈ F := (Finset.mem_filter.mp hk).2
      rw [← permGraph_flipGraph σ G k] at hmem
      exact (hF σ _).mpr hmem
    · intro k₁ _ k₂ _ heq
      exact (permEdge σ).injective heq
    · intro k hk
      refine ⟨(permEdge σ).symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      have hmem : flipGraph G k ∈ F := (Finset.mem_filter.mp hk).2
      rw [← permGraph_flipGraph σ G ((permEdge σ).symm k), Equiv.apply_symm_apply]
      exact (hF σ _).mp hmem

private lemma infl_eq_of_symm {n : ℕ} {F : Finset (SimpleGraph (Fin n))} (hF : IsSymmFamily F)
    (k₁ k₂ : Fin (n.choose 2)) :
    infl (familyBool F) k₁ = infl (familyBool F) k₂ := by
  rcases exists_perm_map_edge k₂ k₁ with ⟨σ, hσ⟩
  unfold infl expect
  congr 1
  let e : (Fin (n.choose 2) → Bool) ≃ (Fin (n.choose 2) → Bool) :=
    (graphEquiv n).symm.trans ((permGraph σ).trans (graphEquiv n))
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  set G : SimpleGraph (Fin n) := (graphEquiv n).symm x
  have h1 : familyBool F (e x) = familyBool F x := by
    simp only [e, familyBool, permGraph, Equiv.trans_apply, Equiv.symm_apply_apply, G,
      decide_eq_decide]
    exact (hF σ G).symm
  have h2 : familyBool F (flip k₁ (e x)) = familyBool F (flip k₂ x) := by
    have hfl1 : (graphEquiv n).symm (flip k₁ (e x)) = flipGraph (G.comap σ) k₁ := by
      simp [e, permGraph, flipGraph, G]
    have hfl2 : (graphEquiv n).symm (flip k₂ x) = flipGraph G k₂ := by
      simp [flipGraph, G]
    have hpf : flipGraph (G.comap σ) k₁ = (flipGraph G k₂).comap σ := by
      rw [← hσ, permGraph_flipGraph]
    unfold familyBool
    rw [hfl1, hfl2, hpf, decide_eq_decide]
    exact (hF σ (flipGraph G k₂)).symm
  rw [h1, h2]

private lemma expect_familyBool {n : ℕ} (F : Finset (SimpleGraph (Fin n))) :
    expect (boolToReal (familyBool F)) = (F.card : ℝ) / (2 : ℝ) ^ (n.choose 2) := by
  unfold expect boolToReal familyBool
  rw [div_eq_inv_mul]
  congr 1
  rw [← Equiv.sum_comp (graphEquiv n)]
  simp only [Equiv.symm_apply_apply, decide_eq_true_eq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have : Finset.univ.filter (fun G : SimpleGraph (Fin n) => G ∈ F) = F := by
    ext G; simp
  rw [this]

private lemma total_infl_eq_two_expect_posSens {N : ℕ} (f : (Fin N → Bool) → Bool) :
    ∑ i : Fin N, infl f i = 2 * expect (fun x => (posSens f x : ℝ)) := by
  have hper_i : ∀ i : Fin N,
      infl f i = 2 * expect (fun x => if f x = false ∧ f (flip i x) = true then (1 : ℝ) else 0) := by
    intro i
    have hfl := expect_flip i (fun x => if f x = false ∧ f (flip i x) = true then (1 : ℝ) else 0)
    have hsum :
        expect (fun x => if f x = false ∧ f (flip i x) = true then (1 : ℝ) else 0) +
          expect (fun x => if f (flip i x) = false ∧ f (flip i (flip i x)) = true then (1 : ℝ) else 0) =
          infl f i := by
      rw [← expect_add]
      unfold infl
      congr 1; ext x
      rw [flip_flip]
      cases hfx : f x <;> cases hfl : f (flip i x) <;> simp [hfx, hfl] <;> norm_num
    linarith only [hfl, hsum]
  simp_rw [hper_i, ← Finset.mul_sum, ← expect_sum]
  congr 2
  ext x
  unfold posSens
  cases hx : f x
  · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
  · simp [hx]

/- ### Section 5: Edge-set degree, backward greedy walk, trichotomy, and additive boost -/

private noncomputable def diffDeg {n : ℕ} (G G' : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun w => ¬ (G.Adj v w ↔ G'.Adj v w))).card

private noncomputable def edgeSetDeg {n : ℕ} (E : Finset (Fin (n.choose 2))) (v : Fin n) : ℕ :=
  (E.filter (fun k => ((eEdge n).symm k).1.1 = v ∨ ((eEdge n).symm k).1.2 = v)).card

private lemma diffDeg_self {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    diffDeg G G v = 0 := by
  simp [diffDeg]

private lemma diffDeg_triangle {n : ℕ} (G₁ G₂ G₃ : SimpleGraph (Fin n)) (v : Fin n) :
    diffDeg G₁ G₃ v ≤ diffDeg G₁ G₂ v + diffDeg G₂ G₃ v := by
  unfold diffDeg
  calc
    ((Finset.univ : Finset (Fin n)).filter (fun w => ¬ (G₁.Adj v w ↔ G₃.Adj v w))).card ≤
        (((Finset.univ : Finset (Fin n)).filter (fun w => ¬ (G₁.Adj v w ↔ G₂.Adj v w))) ∪
         ((Finset.univ : Finset (Fin n)).filter (fun w => ¬ (G₂.Adj v w ↔ G₃.Adj v w)))).card := by
      refine Finset.card_le_card fun w hw => ?_
      have h13 : ¬ (G₁.Adj v w ↔ G₃.Adj v w) := (Finset.mem_filter.mp hw).2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h12 : G₁.Adj v w ↔ G₂.Adj v w
      · right; exact ⟨Finset.mem_univ _, fun h23 => h13 (h12.trans h23)⟩
      · left; exact ⟨Finset.mem_univ _, h12⟩
    _ ≤ _ := Finset.card_union_le _ _

private lemma diffDeg_flipGraph_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (k : Fin (n.choose 2))
    (v : Fin n) :
    diffDeg G (flipGraph G k) v ≤ 1 := by
  unfold diffDeg
  set a := ((eEdge n).symm k).1.1
  set b := ((eEdge n).symm k).1.2
  have hab : a ≠ b := ne_of_lt ((eEdge n).symm k).2
  by_cases hva : v = a
  · calc
      ((Finset.univ : Finset (Fin n)).filter (fun w => ¬ (G.Adj v w ↔ (flipGraph G k).Adj v w))).card ≤
          ({b} : Finset (Fin n)).card := by
        refine Finset.card_le_card fun w hw => ?_
        have h := (flipGraph_adj_iff G k v w).mp (Finset.mem_filter.mp hw).2
        rw [Finset.mem_singleton]
        rcases h with ⟨_, rfl⟩ | ⟨hvb, _⟩
        · rfl
        · exfalso; exact hab (hva.symm.trans hvb)
      _ = 1 := Finset.card_singleton b
  · by_cases hvb : v = b
    · calc
        ((Finset.univ : Finset (Fin n)).filter (fun w => ¬ (G.Adj v w ↔ (flipGraph G k).Adj v w))).card ≤
            ({a} : Finset (Fin n)).card := by
          refine Finset.card_le_card fun w hw => ?_
          have h := (flipGraph_adj_iff G k v w).mp (Finset.mem_filter.mp hw).2
          rw [Finset.mem_singleton]
          rcases h with ⟨hva', _⟩ | ⟨_, rfl⟩
          · exfalso; exact hva hva'
          · rfl
        _ = 1 := Finset.card_singleton a
    · have hemp : (Finset.univ : Finset (Fin n)).filter (fun w => ¬ (G.Adj v w ↔ (flipGraph G k).Adj v w)) = ∅ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        rcases (flipGraph_adj_iff G k v w).mp h with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hva h1
        · exact hvb h2
      rw [hemp]; simp

private lemma diffDeg_le_edgeSetDeg {n : ℕ} (G G' : SimpleGraph (Fin n))
    (E : Finset (Fin (n.choose 2)))
    (hE : ∀ k : Fin (n.choose 2), graphEquiv n G k ≠ graphEquiv n G' k → k ∈ E) (v : Fin n) :
    diffDeg G G' v ≤ edgeSetDeg E v := by
  unfold diffDeg edgeSetDeg
  have hmap : ∀ w ∈ (Finset.univ : Finset (Fin n)).filter (fun w => ¬ (G.Adj v w ↔ G'.Adj v w)),
      ∃ k ∈ E.filter (fun k => ((eEdge n).symm k).1.1 = v ∨ ((eEdge n).symm k).1.2 = v),
        (((eEdge n).symm k).1.1 = v ∧ ((eEdge n).symm k).1.2 = w) ∨
        (((eEdge n).symm k).1.1 = w ∧ ((eEdge n).symm k).1.2 = v) := by
    intro w hw
    have hdiff : ¬ (G.Adj v w ↔ G'.Adj v w) := (Finset.mem_filter.mp hw).2
    have hne : v ≠ w := by
      intro h; subst h; exact hdiff ⟨fun h1 => absurd h1 (G.loopless.irrefl v),
        fun h2 => absurd h2 (G'.loopless.irrefl v)⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set k := eEdge n ⟨(v, w), hlt⟩
      have hne_val : graphEquiv n G k ≠ graphEquiv n G' k := by
        intro heq
        apply hdiff
        have h1 : decide (G.Adj v w) = decide (G'.Adj v w) := by
          simpa [graphEquiv, k] using heq
        exact decide_eq_decide.mp h1
      refine ⟨k, Finset.mem_filter.mpr ⟨hE k hne_val, Or.inl (by simp [k])⟩,
        Or.inl ⟨by simp [k], by simp [k]⟩⟩
    · set k := eEdge n ⟨(w, v), hgt⟩
      have hne_val : graphEquiv n G k ≠ graphEquiv n G' k := by
        intro heq
        apply hdiff
        have h1 : decide (G.Adj w v) = decide (G'.Adj w v) := by
          simpa [graphEquiv, k] using heq
        have h2 := decide_eq_decide.mp h1
        exact (G.adj_comm v w).trans (h2.trans (G'.adj_comm w v))
      refine ⟨k, Finset.mem_filter.mpr ⟨hE k hne_val, Or.inr (by simp [k])⟩,
        Or.inr ⟨by simp [k], by simp [k]⟩⟩
  set S := (Finset.univ : Finset (Fin n)).filter (fun w => ¬ (G.Adj v w ↔ G'.Adj v w))
  set T := E.filter (fun k => ((eEdge n).symm k).1.1 = v ∨ ((eEdge n).symm k).1.2 = v)
  have hcho : ∀ w : {w // w ∈ S}, {k // k ∈ T ∧
      ((((eEdge n).symm k).1.1 = v ∧ ((eEdge n).symm k).1.2 = w.1) ∨
       (((eEdge n).symm k).1.1 = w.1 ∧ ((eEdge n).symm k).1.2 = v))} :=
    fun w => Classical.choice (let ⟨k, hk1, hk2⟩ := hmap w.1 w.2; ⟨⟨k, hk1, hk2⟩⟩)
  have hinj : Function.Injective (fun w : {w // w ∈ S} => (⟨(hcho w).1, (hcho w).2.1⟩ : {k // k ∈ T})) := by
    intro w₁ w₂ heq
    have hk : (hcho w₁).1 = (hcho w₂).1 := congrArg Subtype.val heq
    have h1 := (hcho w₁).2.2
    have h2 := (hcho w₂).2.2
    rw [hk] at h1
    have hab : ((eEdge n).symm (hcho w₂).1).1.1 ≠ ((eEdge n).symm (hcho w₂).1).1.2 :=
      ne_of_lt ((eEdge n).symm (hcho w₂).1).2
    apply Subtype.ext
    rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · exact hb1.symm.trans hb2
    · exfalso; exact hab (ha1.trans hb2.symm)
    · exfalso; exact hab (ha2.trans hb1.symm)
    · exact ha1.symm.trans ha2
  have hle := Fintype.card_le_of_injective _ hinj
  simpa using hle

private lemma edgeSetDeg_union_le {n : ℕ} (E₁ E₂ : Finset (Fin (n.choose 2))) (v : Fin n) :
    edgeSetDeg (E₁ ∪ E₂) v ≤ edgeSetDeg E₁ v + edgeSetDeg E₂ v := by
  unfold edgeSetDeg
  rw [Finset.filter_union]
  exact Finset.card_union_le _ _

private lemma edgeSetDeg_biUnion_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Finset (Fin (n.choose 2))) (v : Fin n) :
    edgeSetDeg (s.biUnion F) v ≤ ∑ a ∈ s, edgeSetDeg (F a) v := by
  induction s using Finset.induction_on with
  | empty => simp [edgeSetDeg]
  | @insert a t ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (edgeSetDeg_union_le _ _ _) (Nat.add_le_add_left ih _)

private lemma sum_edgeSetDeg {n : ℕ} (E : Finset (Fin (n.choose 2))) :
    ∑ v : Fin n, edgeSetDeg E v = 2 * E.card := by
  unfold edgeSetDeg
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hper : ∀ k ∈ E,
      ∑ v : Fin n, (if ((eEdge n).symm k).1.1 = v ∨ ((eEdge n).symm k).1.2 = v then 1 else 0) = 2 := by
    intro k _
    set a := ((eEdge n).symm k).1.1
    set b := ((eEdge n).symm k).1.2
    have hab : a ≠ b := ne_of_lt ((eEdge n).symm k).2
    rw [← Finset.card_filter]
    have hset : (Finset.univ : Finset (Fin n)).filter (fun v => a = v ∨ b = v) = {a, b} := by
      ext v; simp [eq_comm]
    rw [hset, Finset.card_pair hab]
  rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_incident_edges_single {n : ℕ} (v : Fin n) :
    ((Finset.univ : Finset (Fin (n.choose 2))).filter
      (fun k => ((eEdge n).symm k).1.1 = v ∨ ((eEdge n).symm k).1.2 = v)).card ≤ n := by
  set S := (Finset.univ : Finset (Fin (n.choose 2))).filter
    (fun k => ((eEdge n).symm k).1.1 = v ∨ ((eEdge n).symm k).1.2 = v)
  let other : {k // k ∈ S} → Fin n := fun k =>
    if ((eEdge n).symm k.1).1.1 = v then ((eEdge n).symm k.1).1.2 else ((eEdge n).symm k.1).1.1
  have hinj : Function.Injective other := by
    intro k₁ k₂ heq
    have hk1 := (Finset.mem_filter.mp k₁.2).2
    have hk2 := (Finset.mem_filter.mp k₂.2).2
    have hlt1 : ((eEdge n).symm k₁.1).1.1 < ((eEdge n).symm k₁.1).1.2 := ((eEdge n).symm k₁.1).2
    have hlt2 : ((eEdge n).symm k₂.1).1.1 < ((eEdge n).symm k₂.1).1.2 := ((eEdge n).symm k₂.1).2
    apply Subtype.ext
    apply (eEdge n).symm.injective
    apply Subtype.ext
    dsimp only [other] at heq
    by_cases h1 : ((eEdge n).symm k₁.1).1.1 = v <;> by_cases h2 : ((eEdge n).symm k₂.1).1.1 = v
    · simp only [h1, h2, ↓reduceIte] at heq
      exact Prod.ext (h1.trans h2.symm) heq
    · simp only [h1, h2, ↓reduceIte] at heq
      have hb2 : ((eEdge n).symm k₂.1).1.2 = v := hk2.resolve_left h2
      rw [h1, heq] at hlt1
      rw [hb2] at hlt2
      exact absurd hlt1 (lt_asymm hlt2)
    · simp only [h1, h2, ↓reduceIte] at heq
      have hb1 : ((eEdge n).symm k₁.1).1.2 = v := hk1.resolve_left h1
      rw [hb1] at hlt1
      rw [h2, ← heq] at hlt2
      exact absurd hlt1 (lt_asymm hlt2)
    · simp only [h1, h2, ↓reduceIte] at heq
      have hb1 : ((eEdge n).symm k₁.1).1.2 = v := hk1.resolve_left h1
      have hb2 : ((eEdge n).symm k₂.1).1.2 = v := hk2.resolve_left h2
      exact Prod.ext heq (hb1.trans hb2.symm)
  have hle := Fintype.card_le_of_injective other hinj
  simpa using hle

private lemma card_incident_edges_le {n : ℕ} (B : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin (n.choose 2))).filter
      (fun k => ((eEdge n).symm k).1.1 ∈ B ∨ ((eEdge n).symm k).1.2 ∈ B)).card ≤ B.card * n := by
  have hsub :
      (Finset.univ : Finset (Fin (n.choose 2))).filter
        (fun k => ((eEdge n).symm k).1.1 ∈ B ∨ ((eEdge n).symm k).1.2 ∈ B) ⊆
      B.biUnion (fun v => (Finset.univ : Finset (Fin (n.choose 2))).filter
        (fun k => ((eEdge n).symm k).1.1 = v ∨ ((eEdge n).symm k).1.2 = v)) := by
    intro k hk
    rw [Finset.mem_biUnion]
    rcases (Finset.mem_filter.mp hk).2 with h1 | h2
    · exact ⟨((eEdge n).symm k).1.1, h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
    · exact ⟨((eEdge n).symm k).1.2, h2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩
  calc
    _ ≤ (B.biUnion (fun v => (Finset.univ : Finset (Fin (n.choose 2))).filter
          (fun k => ((eEdge n).symm k).1.1 = v ∨ ((eEdge n).symm k).1.2 = v))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ v ∈ B, ((Finset.univ : Finset (Fin (n.choose 2))).filter
          (fun k => ((eEdge n).symm k).1.1 = v ∨ ((eEdge n).symm k).1.2 = v)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ B, n := Finset.sum_le_sum fun v _ => card_incident_edges_single v
    _ = B.card * n := by simp

private lemma exists_low_deg_edge {n : ℕ} (E S : Finset (Fin (n.choose 2))) (D : ℕ)
    (hdeg : ∀ v, edgeSetDeg E v ≤ D)
    (hcap : 2 * n * E.card < S.card * D) :
    ∃ e ∈ S, ∀ v, edgeSetDeg (insert e E) v ≤ D := by
  have hD_pos : 0 < D := by
    by_contra h0
    have hD0 : D = 0 := by omega
    rw [hD0, mul_zero] at hcap
    omega
  set B : Finset (Fin n) := Finset.univ.filter (fun v => D ≤ edgeSetDeg E v)
  have hBD : B.card * D ≤ 2 * E.card := by
    calc
      B.card * D = ∑ _v ∈ B, D := by simp
      _ ≤ ∑ v ∈ B, edgeSetDeg E v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v : Fin n, edgeSetDeg E v :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 2 * E.card := sum_edgeSetDeg E
  have hBn : B.card * n < S.card := by
    have hmul : (B.card * n) * D < S.card * D := by
      calc
        (B.card * n) * D = n * (B.card * D) := by ring
        _ ≤ n * (2 * E.card) := Nat.mul_le_mul_left n hBD
        _ = 2 * n * E.card := by ring
        _ < S.card * D := hcap
    exact Nat.lt_of_mul_lt_mul_right hmul
  set BadE : Finset (Fin (n.choose 2)) :=
    Finset.univ.filter (fun k => ((eEdge n).symm k).1.1 ∈ B ∨ ((eEdge n).symm k).1.2 ∈ B)
  have hBad_lt : BadE.card < S.card := lt_of_le_of_lt (card_incident_edges_le B) hBn
  have hne : (S \ BadE).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : S ⊆ BadE := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact not_lt.mpr (Finset.card_le_card hsub) hBad_lt
  rcases hne with ⟨e, he⟩
  have heS : e ∈ S := (Finset.mem_sdiff.mp he).1
  have heNotBad : e ∉ BadE := (Finset.mem_sdiff.mp he).2
  refine ⟨e, heS, fun v => ?_⟩
  by_cases hinc : ((eEdge n).symm e).1.1 = v ∨ ((eEdge n).symm e).1.2 = v
  · have hvNotB : v ∉ B := by
      intro hvB
      apply heNotBad
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hinc with h1 | h2
      · left; rwa [h1]
      · right; rwa [h2]
    have hvlt : edgeSetDeg E v < D := by
      have : ¬(D ≤ edgeSetDeg E v) := fun h => hvNotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    have hstep : edgeSetDeg (insert e E) v ≤ edgeSetDeg E v + 1 := by
      unfold edgeSetDeg
      calc
        ((insert e E).filter (fun k => ((eEdge n).symm k).1.1 = v ∨ ((eEdge n).symm k).1.2 = v)).card ≤
            (insert e (E.filter (fun k => ((eEdge n).symm k).1.1 = v ∨ ((eEdge n).symm k).1.2 = v))).card := by
          refine Finset.card_le_card fun k hk => ?_
          rcases Finset.mem_filter.mp hk with ⟨hk1, hk2⟩
          rcases Finset.mem_insert.mp hk1 with rfl | hkE
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hkE, hk2⟩)
        _ ≤ _ := Finset.card_insert_le _ _
    omega
  · have hsame : edgeSetDeg (insert e E) v = edgeSetDeg E v := by
      unfold edgeSetDeg
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hkE, hkv⟩
        · exact absurd hkv hinc
        · exact ⟨hkE, hkv⟩
      · rintro ⟨hkE, hkv⟩
        exact ⟨Or.inr hkE, hkv⟩
    rw [hsame]
    exact hdeg v

private inductive StepKind
  | case1 : StepKind
  | case2 (j : ℕ) : StepKind
  | case3 (j : ℕ) : StepKind
  deriving DecidableEq

private noncomputable def nextSet {n : ℕ} (F : Finset (SimpleGraph (Fin n))) :
    StepKind → Finset (SimpleGraph (Fin n))
  | StepKind.case1 =>
      F ∪ Finset.univ.filter (fun G => 0 < graphPosSens F G)
  | StepKind.case2 j =>
      F ∪ Finset.univ.filter (fun G => 2 ^ j ≤ graphPosSens F G ∧ graphPosSens F G < 2 ^ (j + 1))
  | StepKind.case3 j =>
      F ∪ Finset.univ.filter (fun G => 2 ^ j ≤ graphPosSens F G ∧ graphPosSens F G < 2 ^ (j + 1))

private lemma subset_nextSet {n : ℕ} (F : Finset (SimpleGraph (Fin n))) (k : StepKind) :
    F ⊆ nextSet F k := by
  cases k <;> exact Finset.subset_union_left

private lemma nextSet_symm {n : ℕ} {F : Finset (SimpleGraph (Fin n))} (hF : IsSymmFamily F)
    (k : StepKind) :
    IsSymmFamily (nextSet F k) := by
  intro σ G
  cases k <;> simp only [nextSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    graphPosSens_comap hF σ G, hF σ G]

private noncomputable def applySteps {n : ℕ} (F : Finset (SimpleGraph (Fin n)))
    (steps : List StepKind) : Finset (SimpleGraph (Fin n)) :=
  steps.foldl nextSet F

private lemma backward_greedy_walk {n : ℕ} (hn : 1 ≤ n) :
    ∀ (steps : List StepKind) (F₀ : Finset (SimpleGraph (Fin n)))
      (D : StepKind → ℕ) (R : StepKind → Finset (Fin (n.choose 2))),
      (∀ k v, edgeSetDeg (R k) v ≤ D k) →
      (R StepKind.case1).card + steps.count StepKind.case1 ≤ D StepKind.case1 →
      (∀ j, 2 * n * ((R (StepKind.case2 j)).card + steps.count (StepKind.case2 j)) ≤
        2 ^ j * D (StepKind.case2 j)) →
      (∀ j, 2 * n * ((R (StepKind.case3 j)).card + steps.count (StepKind.case3 j)) ≤
        2 ^ j * D (StepKind.case3 j)) →
      ∀ G ∈ applySteps F₀ steps,
        ∃ G₀ ∈ F₀, ∃ R' : StepKind → Finset (Fin (n.choose 2)),
          (∀ k, R k ⊆ R' k) ∧
          (∀ k v, edgeSetDeg (R' k) v ≤ D k) ∧
          (∀ e : Fin (n.choose 2), graphEquiv n G e ≠ graphEquiv n G₀ e →
            ∃ k ∈ steps, e ∈ R' k) := by
  intro steps
  induction steps using List.reverseRecOn with
  | nil =>
    intro F₀ D R hdeg _ _ _ G hG
    refine ⟨G, hG, R, fun _ => Finset.Subset.refl _, hdeg, fun e he => absurd rfl he⟩
  | append_singleton steps' sk ih =>
    intro F₀ D R hdeg h1 h2 h3 G hG
    have hfold : applySteps F₀ (steps' ++ [sk]) = nextSet (applySteps F₀ steps') sk := by
      simp [applySteps]
    rw [hfold] at hG
    set Fp := applySteps F₀ steps'
    have hcnt_le : ∀ k, steps'.count k ≤ (steps' ++ [sk]).count k := by
      intro k; rw [List.count_append]; omega
    by_cases hGp : G ∈ Fp
    · rcases ih F₀ D R hdeg
          (le_trans (Nat.add_le_add_left (hcnt_le _) _) h1)
          (fun j => le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (hcnt_le _) _)) (h2 j))
          (fun j => le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (hcnt_le _) _)) (h3 j))
          G hGp with ⟨G₀, hG₀, R', hsub, hdeg', hdiff⟩
      exact ⟨G₀, hG₀, R', hsub, hdeg', fun e he =>
        let ⟨k, hk, heR⟩ := hdiff e he
        ⟨k, List.mem_append_left _ hk, heR⟩⟩
    · -- G ∉ Fp, so G was added at step sk
      have hex_edge : ∃ e : Fin (n.choose 2), flipGraph G e ∈ Fp ∧
          ∀ v, edgeSetDeg (insert e (R sk)) v ≤ D sk := by
        cases sk with
        | case1 =>
          have hpos : 0 < graphPosSens Fp G := by
            rcases Finset.mem_union.mp hG with h | h
            · exact absurd h hGp
            · exact (Finset.mem_filter.mp h).2
          rw [graphPosSens_eq, if_neg hGp, Finset.card_pos] at hpos
          rcases hpos with ⟨e, he⟩
          refine ⟨e, (Finset.mem_filter.mp he).2, fun v => ?_⟩
          have hcnt1 : 1 ≤ (steps' ++ [StepKind.case1]).count StepKind.case1 := by
            rw [List.count_append]; simp
          have hcard : (insert e (R StepKind.case1)).card ≤ D StepKind.case1 := by
            have := Finset.card_insert_le e (R StepKind.case1)
            omega
          exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hcard
        | case2 j =>
          have hge : 2 ^ j ≤ graphPosSens Fp G := by
            rcases Finset.mem_union.mp hG with h | h
            · exact absurd h hGp
            · exact (Finset.mem_filter.mp h).2.1
          rw [graphPosSens_eq, if_neg hGp] at hge
          set S := (Finset.univ : Finset (Fin (n.choose 2))).filter (fun k => flipGraph G k ∈ Fp)
          have hcnt1 : 1 ≤ (steps' ++ [StepKind.case2 j]).count (StepKind.case2 j) := by
            rw [List.count_append]; simp
          have hcap : 2 * n * (R (StepKind.case2 j)).card < S.card * D (StepKind.case2 j) := by
            have hlt : (R (StepKind.case2 j)).card <
                (R (StepKind.case2 j)).card + (steps' ++ [StepKind.case2 j]).count (StepKind.case2 j) := by
              omega
            calc
              2 * n * (R (StepKind.case2 j)).card <
                  2 * n * ((R (StepKind.case2 j)).card +
                    (steps' ++ [StepKind.case2 j]).count (StepKind.case2 j)) :=
                Nat.mul_lt_mul_of_pos_left hlt (by omega)
              _ ≤ 2 ^ j * D (StepKind.case2 j) := h2 j
              _ ≤ S.card * D (StepKind.case2 j) := Nat.mul_le_mul_right _ hge
          rcases exists_low_deg_edge (R (StepKind.case2 j)) S (D (StepKind.case2 j))
            (hdeg (StepKind.case2 j)) hcap with ⟨e, heS, hdeg_ins⟩
          exact ⟨e, (Finset.mem_filter.mp heS).2, hdeg_ins⟩
        | case3 j =>
          have hge : 2 ^ j ≤ graphPosSens Fp G := by
            rcases Finset.mem_union.mp hG with h | h
            · exact absurd h hGp
            · exact (Finset.mem_filter.mp h).2.1
          rw [graphPosSens_eq, if_neg hGp] at hge
          set S := (Finset.univ : Finset (Fin (n.choose 2))).filter (fun k => flipGraph G k ∈ Fp)
          have hcnt1 : 1 ≤ (steps' ++ [StepKind.case3 j]).count (StepKind.case3 j) := by
            rw [List.count_append]; simp
          have hcap : 2 * n * (R (StepKind.case3 j)).card < S.card * D (StepKind.case3 j) := by
            have hlt : (R (StepKind.case3 j)).card <
                (R (StepKind.case3 j)).card + (steps' ++ [StepKind.case3 j]).count (StepKind.case3 j) := by
              omega
            calc
              2 * n * (R (StepKind.case3 j)).card <
                  2 * n * ((R (StepKind.case3 j)).card +
                    (steps' ++ [StepKind.case3 j]).count (StepKind.case3 j)) :=
                Nat.mul_lt_mul_of_pos_left hlt (by omega)
              _ ≤ 2 ^ j * D (StepKind.case3 j) := h3 j
              _ ≤ S.card * D (StepKind.case3 j) := Nat.mul_le_mul_right _ hge
          rcases exists_low_deg_edge (R (StepKind.case3 j)) S (D (StepKind.case3 j))
            (hdeg (StepKind.case3 j)) hcap with ⟨e, heS, hdeg_ins⟩
          exact ⟨e, (Finset.mem_filter.mp heS).2, hdeg_ins⟩
      rcases hex_edge with ⟨e, heFp, hdeg_ins⟩
      let R₁ : StepKind → Finset (Fin (n.choose 2)) := Function.update R sk (insert e (R sk))
      have hR₁_deg : ∀ k v, edgeSetDeg (R₁ k) v ≤ D k := by
        intro k v
        by_cases hk : k = sk
        · subst hk; simpa [R₁] using hdeg_ins v
        · simpa [R₁, hk] using hdeg k v
      have hR₁_card : ∀ k, (R₁ k).card + steps'.count k ≤ (R k).card + (steps' ++ [sk]).count k := by
        intro k
        rw [List.count_append]
        by_cases hk : k = sk
        · subst hk
          simp only [R₁, Function.update_self, List.count_singleton, beq_self_eq_true, ↓reduceIte]
          have := Finset.card_insert_le e (R k)
          omega
        · simp only [R₁, Function.update_of_ne hk, List.count_singleton]
          omega
      rcases ih F₀ D R₁ hR₁_deg
          (le_trans (hR₁_card StepKind.case1) h1)
          (fun j => le_trans (Nat.mul_le_mul_left _ (hR₁_card (StepKind.case2 j))) (h2 j))
          (fun j => le_trans (Nat.mul_le_mul_left _ (hR₁_card (StepKind.case3 j))) (h3 j))
          (flipGraph G e) heFp with ⟨G₀, hG₀, R', hsub₁, hdeg', hdiff₁⟩
      refine ⟨G₀, hG₀, R', ?_, hdeg', ?_⟩
      · intro k
        by_cases hk : k = sk
        · subst hk
          exact Finset.Subset.trans (Finset.subset_insert e (R k)) (by simpa [R₁] using hsub₁ k)
        · simpa [R₁, hk] using hsub₁ k
      · intro e' he'
        by_cases hee : e' = e
        · subst hee
          refine ⟨sk, List.mem_append_right _ (by simp), ?_⟩
          have hmem1 : e' ∈ R₁ sk := by simp [R₁]
          exact hsub₁ sk hmem1
        · have hfl_eq : graphEquiv n (flipGraph G e) e' = graphEquiv n G e' := by
            simp [flipGraph, flip_apply_ne hee]
          rw [← hfl_eq] at he'
          rcases hdiff₁ e' he' with ⟨k, hk, he'R⟩
          exact ⟨k, List.mem_append_left _ hk, he'R⟩

private lemma tendsto_pow_mul_exp_neg_const (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-(c * x))) atTop (nhds 0) := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have h2 : Tendsto (fun x : ℝ => c * x) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_id
  have h3 := h1.comp h2
  have h4 : Tendsto (fun x : ℝ => (c ^ k)⁻¹ * ((c * x) ^ k * Real.exp (-(c * x)))) atTop (nhds 0) := by
    simpa using h3.const_mul (c ^ k)⁻¹
  refine h4.congr fun x => ?_
  have hck : c ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hc)
  rw [mul_pow]
  field_simp

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s₁ ∪ s₂, f a ≤ ∑ a ∈ s₁, f a + ∑ a ∈ s₂, f a := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ a ∈ s₁ ∩ s₂, f a := Finset.sum_nonneg fun a _ => hf a
  linarith only [h, hnn]

private noncomputable def mu {n : ℕ} (F : Finset (SimpleGraph (Fin n))) : ℝ :=
  (F.card : ℝ) / (2 : ℝ) ^ (n.choose 2)

private noncomputable def stepGain (η : ℝ) (n : ℕ) : StepKind → ℝ
  | StepKind.case1 =>
      η * Real.log (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)
  | StepKind.case2 j =>
      η * Real.sqrt (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / (2 : ℝ) ^ j
  | StepKind.case3 j =>
      η * Real.sqrt (Real.log (n : ℝ)) /
        (30000 * Real.log (Real.log (n : ℝ)) * (Real.sqrt 2) ^ j)

private def isValidStep (n : ℕ) : StepKind → Prop
  | StepKind.case1 => True
  | StepKind.case2 j =>
      j ≤ Nat.log 2 (n.choose 2) ∧ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (2 : ℝ) ^ j
  | StepKind.case3 j =>
      j ≤ Nat.log 2 (n.choose 2) ∧
      (n : ℝ) * Real.log (n : ℝ) / (Real.log (Real.log (n : ℝ))) ^ 4 < (2 : ℝ) ^ j ∧
      (2 : ℝ) ^ j < (n : ℝ) * (Real.log (n : ℝ)) ^ 2

private structure GoodN (η rStep : ℝ) (n : ℕ) : Prop where
  hn : 100 ≤ n
  hL : 200 ≤ Real.log (n : ℝ)
  hM : 10000 ≤ Real.log (Real.log (n : ℝ))
  hM_le_L : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ)
  hM4_le_L : (Real.log (Real.log (n : ℝ))) ^ 4 ≤ Real.log (n : ℝ)
  hM_sqrtL : 4 * Real.log (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log (n : ℝ)) / 10000
  htail : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 9 * Real.exp (-((23 / 100 : ℝ) * Real.log (n : ℝ))) ≤ η / 4
  hdeg_budget :
    7 / Real.log (Real.log (n : ℝ)) +
      240000 * (Real.log (Real.log (n : ℝ))) ^ 4 / Real.log (n : ℝ) +
      (1 + 3 * Real.log (n : ℝ) + 4 * Real.log (Real.log (n : ℝ))) / Real.sqrt (n : ℝ) ≤ rStep

private lemma exists_goodN {η rStep : ℝ} (hη : 0 < η) (hr : 0 < rStep) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → GoodN η rStep n := by
  have hL_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hM_top : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL_top
  have h_n : ∀ᶠ n : ℕ in atTop, 100 ≤ n := Filter.eventually_ge_atTop 100
  have h_L : ∀ᶠ n : ℕ in atTop, 200 ≤ Real.log (n : ℝ) := hL_top.eventually_ge_atTop 200
  have h_M : ∀ᶠ n : ℕ in atTop, 10000 ≤ Real.log (Real.log (n : ℝ)) :=
    hM_top.eventually_ge_atTop 10000
  have h_M_inv : ∀ᶠ n : ℕ in atTop, 7 / Real.log (Real.log (n : ℝ)) ≤ rStep / 3 := by
    filter_upwards [hM_top.eventually_ge_atTop (max 1 (21 / rStep))] with n hn
    have h1 : (0 : ℝ) < Real.log (Real.log (n : ℝ)) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hn)
    have h2 : 21 / rStep ≤ Real.log (Real.log (n : ℝ)) := le_trans (le_max_right _ _) hn
    rw [div_le_iff₀ h1]
    have h3 : 21 ≤ rStep * Real.log (Real.log (n : ℝ)) := by
      rwa [div_le_iff₀ hr, mul_comm] at h2
    linarith only [h3]
  have h_M4_L : Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 4 / Real.log (n : ℝ)) atTop (nhds 0) := by
    have h0 := (tendsto_pow_mul_exp_neg_const 4 (c := 1) (by norm_num)).comp hM_top
    refine h0.congr' ?_
    filter_upwards [h_L] with n hn
    have hLpos : 0 < Real.log (n : ℝ) := by linarith only [hn]
    dsimp only [Function.comp_apply]
    rw [one_mul, Real.exp_neg, Real.exp_log hLpos, div_eq_mul_inv]
  have h_M4_1 : ∀ᶠ n : ℕ in atTop, (Real.log (Real.log (n : ℝ))) ^ 4 / Real.log (n : ℝ) ≤ min 1 (rStep / 720000) := by
    have hpos : 0 < min (1 : ℝ) (rStep / 720000) := lt_min (by norm_num) (by positivity)
    filter_upwards [h_M4_L.eventually (Iio_mem_nhds hpos)] with n hn
    exact le_of_lt hn
  have h_M_sqrtL : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.sqrt (Real.log (n : ℝ))) atTop (nhds 0) := by
    have h0 := (tendsto_pow_mul_exp_neg_const 1 (c := 1 / 2) (by norm_num)).comp hM_top
    refine h0.congr' ?_
    filter_upwards [h_L] with n hn
    have hLpos : 0 < Real.log (n : ℝ) := by linarith only [hn]
    dsimp only [Function.comp_apply]
    rw [pow_one, Real.exp_neg, div_eq_mul_inv]
    congr 2
    have hsq : Real.sqrt (Real.log (n : ℝ)) = Real.exp ((1 / 2 : ℝ) * Real.log (Real.log (n : ℝ))) := by
      have hsq2 : (Real.exp ((1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)))) ^ 2 = Real.log (n : ℝ) := by
        rw [sq, ← Real.exp_add]
        have : (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) + (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) =
            Real.log (Real.log (n : ℝ)) := by ring
        rw [this, Real.exp_log hLpos]
      conv_lhs => rw [← hsq2]
      rw [Real.sqrt_sq (Real.exp_pos _).le]
    exact hsq.symm
  have h_M_sqrtL_ev : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) ≤ 1 / 40000 := by
    filter_upwards [h_M_sqrtL.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40000))] with n hn
    exact le_of_lt hn
  have h_tail_lim : Tendsto
      (fun n : ℕ => (Real.log (n : ℝ)) ^ 9 * Real.exp (-((23 / 100 : ℝ) * Real.log (n : ℝ)))) atTop (nhds 0) :=
    (tendsto_pow_mul_exp_neg_const 9 (c := 23 / 100) (by norm_num)).comp hL_top
  have h_tail_ev : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ)) ^ 9 * Real.exp (-((23 / 100 : ℝ) * Real.log (n : ℝ))) ≤ η / 2 := by
    filter_upwards [h_tail_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 2))] with n hn
    exact le_of_lt hn
  have h_L_sqrtn : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
    have h0 := (tendsto_pow_mul_exp_neg_const 1 (c := 1 / 2) (by norm_num)).comp hL_top
    refine h0.congr' ?_
    filter_upwards [h_n] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    dsimp only [Function.comp_apply]
    rw [pow_one, Real.exp_neg, div_eq_mul_inv]
    congr 2
    have hsq : Real.sqrt (n : ℝ) = Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by
      have hsq2 : (Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ))) ^ 2 = (n : ℝ) := by
        rw [sq, ← Real.exp_add]
        have : (1 / 2 : ℝ) * Real.log (n : ℝ) + (1 / 2 : ℝ) * Real.log (n : ℝ) = Real.log (n : ℝ) := by ring
        rw [this, Real.exp_log hnpos]
      conv_lhs => rw [← hsq2]
      rw [Real.sqrt_sq (Real.exp_pos _).le]
    exact hsq.symm
  have h_L_sqrtn_ev : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ rStep / 24 := by
    filter_upwards [h_L_sqrtn.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < rStep / 24))] with n hn
    exact le_of_lt hn
  have hall : ∀ᶠ n : ℕ in atTop, GoodN η rStep n := by
    filter_upwards [h_n, h_L, h_M, h_M_inv, h_M4_1, h_M_sqrtL_ev, h_tail_ev, h_L_sqrtn_ev] with
      n hn hL hM hMinv hM4 hMsL htl hLsn
    have hLpos : 0 < Real.log (n : ℝ) := by linarith only [hL]
    have hMpos : 0 < Real.log (Real.log (n : ℝ)) := by linarith only [hM]
    have hM_le_L : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos hLpos
      linarith only [this]
    have hM4_le_L : (Real.log (Real.log (n : ℝ))) ^ 4 ≤ Real.log (n : ℝ) := by
      have h1 : (Real.log (Real.log (n : ℝ))) ^ 4 / Real.log (n : ℝ) ≤ 1 :=
        le_trans hM4 (min_le_left _ _)
      rwa [div_le_one hLpos] at h1
    have hM4_bud : 240000 * (Real.log (Real.log (n : ℝ))) ^ 4 / Real.log (n : ℝ) ≤ rStep / 3 := by
      have h1 : (Real.log (Real.log (n : ℝ))) ^ 4 / Real.log (n : ℝ) ≤ rStep / 720000 :=
        le_trans hM4 (min_le_right _ _)
      have : 240000 * ((Real.log (Real.log (n : ℝ))) ^ 4 / Real.log (n : ℝ)) ≤ rStep / 3 := by
        linarith only [h1]
      rwa [← mul_div_assoc] at this
    have hMsL' : 4 * Real.log (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log (n : ℝ)) / 10000 := by
      have hspos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hLpos
      rw [div_le_iff₀ hspos] at hMsL
      linarith only [hMsL]
    have htail' : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 9 *
        Real.exp (-((23 / 100 : ℝ) * Real.log (n : ℝ))) ≤ η / 4 := by
      linarith only [htl]
    have hlast : (1 + 3 * Real.log (n : ℝ) + 4 * Real.log (Real.log (n : ℝ))) / Real.sqrt (n : ℝ) ≤
        rStep / 3 := by
      have hnum : 1 + 3 * Real.log (n : ℝ) + 4 * Real.log (Real.log (n : ℝ)) ≤ 8 * Real.log (n : ℝ) := by
        linarith only [hL, hM_le_L]
      have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
      calc
        (1 + 3 * Real.log (n : ℝ) + 4 * Real.log (Real.log (n : ℝ))) / Real.sqrt (n : ℝ) ≤
            (8 * Real.log (n : ℝ)) / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right hnum hsn_pos.le
        _ = 8 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by ring
        _ ≤ 8 * (rStep / 24) := by linarith only [hLsn]
        _ = rStep / 3 := by ring
    exact ⟨hn, hL, hM, hM_le_L, hM4_le_L, hMsL', htail', by linarith only [hMinv, hM4_bud, hlast]⟩
  exact Filter.eventually_atTop.mp hall

private lemma symm_trichotomy {η rStep : ℝ} {n : ℕ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hg : GoodN η rStep n) {F : Finset (SimpleGraph (Fin n))} (hF : IsSymmFamily F)
    (hlo : η ≤ mu F) (hhi : mu F ≤ 1 - η) :
    ∃ k : StepKind, isValidStep n k ∧ 0 < stepGain η n k ∧ stepGain η n k ≤ mu (nextSet F k) - mu F := by
  set N : ℕ := n.choose 2
  set L : ℝ := Real.log (n : ℝ)
  set M : ℝ := Real.log L
  set J : ℕ := Nat.log 2 N
  set f : (Fin N → Bool) → Bool := familyBool F
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := hg.hn
    exact_mod_cast (by omega : 0 < n)
  have hL_pos : 0 < L := by linarith only [hg.hL]
  have hM_pos : 0 < M := by linarith only [hg.hM]
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    have h1 : 2 * N = n * (n - 1) := by
      have := Nat.choose_two_right n
      have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      omega
    have h2 : n * n ≤ 4 * N := by
      have hn2 : 2 ≤ n := by have := hg.hn; omega
      have hsub : n = (n - 1) + 1 := by omega
      nlinarith only [h1, hn2, hsub]
    have h3 : ((n * n : ℕ) : ℝ) ≤ ((4 * N : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    nlinarith only [h3]
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
    exact_mod_cast this
  have hJ_le : ((J + 1 : ℕ) : ℝ) ≤ 3 * L := by
    have h2J : (2 : ℕ) ^ J ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hN_le : N ≤ n ^ 2 := by
      calc
        N = n * (n - 1) / 2 := Nat.choose_two_right n
        _ ≤ n * (n - 1) := Nat.div_le_self _ _
        _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        _ = n ^ 2 := by ring
    have h2J_le : ((2 : ℝ) ^ J) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℕ) ^ J ≤ n ^ 2 := le_trans h2J hN_le
      exact_mod_cast this
    have hlog : (J : ℝ) * Real.log 2 ≤ 2 * L := by
      have := Real.log_le_log (by positivity) h2J_le
      rw [Real.log_pow, Real.log_pow] at this
      simpa [L] using this
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith only [Real.log_two_gt_d9]
    have hJ_bound : (J : ℝ) ≤ 4 * L := by nlinarith only [hlog, hlog2]
    -- Wait: 2 / log 2 ≈ 2.885 < 2.9, so use 0.69 ≤ log 2!
    have hlog2' : (69 / 100 : ℝ) ≤ Real.log 2 := by
      linarith only [Real.log_two_gt_d9]
    have hJ_bound' : (J : ℝ) ≤ (200 / 69 : ℝ) * L := by nlinarith only [hlog, hlog2']
    push_cast
    linarith only [hJ_bound', hg.hL]
  -- Bucket probabilities p j
  set Ppos : ℝ := expect (fun x => if 0 < posSens f x then (1 : ℝ) else 0)
  set p : ℕ → ℝ := fun j =>
    expect (fun x => if 2 ^ j ≤ posSens f x ∧ posSens f x < 2 ^ (j + 1) then (1 : ℝ) else 0)
  have hPpos_eq : mu (nextSet F StepKind.case1) - mu F = Ppos := by
    have hdisj : Disjoint F (Finset.univ.filter (fun G : SimpleGraph (Fin n) => 0 < graphPosSens F G)) := by
      rw [Finset.disjoint_left]
      intro G hGF hGpos
      have h0 : 0 < graphPosSens F G := (Finset.mem_filter.mp hGpos).2
      rw [graphPosSens_eq, if_pos hGF] at h0
      omega
    have hcard : (nextSet F StepKind.case1).card =
        F.card + (Finset.univ.filter (fun G : SimpleGraph (Fin n) => 0 < graphPosSens F G)).card :=
      Finset.card_union_of_disjoint hdisj
    have hmu_sub : mu (nextSet F StepKind.case1) - mu F =
        ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => 0 < graphPosSens F G)).card : ℝ) / (2 : ℝ) ^ N := by
      unfold mu
      rw [hcard, Nat.cast_add]
      ring
    rw [hmu_sub]
    unfold Ppos expect
    rw [div_eq_inv_mul]
    congr 1
    rw [← Equiv.sum_comp (graphEquiv n)]
    simp only [graphPosSens, f]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
  have hp_eq : ∀ j, mu (nextSet F (StepKind.case2 j)) - mu F = p j ∧
      mu (nextSet F (StepKind.case3 j)) - mu F = p j := by
    intro j
    have hsame : nextSet F (StepKind.case3 j) = nextSet F (StepKind.case2 j) := rfl
    rw [hsame]
    suffices h : mu (nextSet F (StepKind.case2 j)) - mu F = p j from ⟨h, h⟩
    have hdisj : Disjoint F (Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
        2 ^ j ≤ graphPosSens F G ∧ graphPosSens F G < 2 ^ (j + 1))) := by
      rw [Finset.disjoint_left]
      intro G hGF hGb
      have h0 : 2 ^ j ≤ graphPosSens F G := (Finset.mem_filter.mp hGb).2.1
      rw [graphPosSens_eq, if_pos hGF] at h0
      have : 0 < 2 ^ j := pow_pos (by norm_num) j
      omega
    have hcard : (nextSet F (StepKind.case2 j)).card =
        F.card + (Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
          2 ^ j ≤ graphPosSens F G ∧ graphPosSens F G < 2 ^ (j + 1))).card :=
      Finset.card_union_of_disjoint hdisj
    have hmu_sub : mu (nextSet F (StepKind.case2 j)) - mu F =
        ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
          2 ^ j ≤ graphPosSens F G ∧ graphPosSens F G < 2 ^ (j + 1))).card : ℝ) / (2 : ℝ) ^ N := by
      unfold mu
      rw [hcard, Nat.cast_add]
      ring
    rw [hmu_sub]
    unfold p expect
    rw [div_eq_inv_mul]
    congr 1
    rw [← Equiv.sum_comp (graphEquiv n)]
    simp only [graphPosSens, f]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
  -- Partition identities for p j
  have hps_le_N : ∀ x : Fin N → Bool, posSens f x ≤ N := by
    intro x
    unfold posSens
    split_ifs
    · omega
    · simpa [Fintype.card_fin] using
        Finset.card_le_univ ((Finset.univ : Finset (Fin N)).filter fun i => f (flip i x) = true)
  have hsum_p : ∑ j ∈ Finset.range (J + 1), p j = Ppos := by
    unfold p Ppos
    rw [← expect_sum]
    congr 1; ext x
    by_cases h0 : 0 < posSens f x
    · simp only [h0, ↓reduceIte]
      set j₀ := Nat.log 2 (posSens f x)
      have hj0_le : 2 ^ j₀ ≤ posSens f x := Nat.pow_log_le_self 2 (by omega)
      have hj0_lt : posSens f x < 2 ^ (j₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hj0_mem : j₀ ∈ Finset.range (J + 1) := by
        rw [Finset.mem_range]
        have : j₀ ≤ J := Nat.log_mono_right (hps_le_N x)
        omega
      have hterm : ∀ j ∈ Finset.range (J + 1),
          (if 2 ^ j ≤ posSens f x ∧ posSens f x < 2 ^ (j + 1) then (1 : ℝ) else 0) =
            if j = j₀ then 1 else 0 := by
        intro j _
        by_cases hj : j = j₀
        · subst hj; simp [hj0_le, hj0_lt]
        · simp only [hj, ↓reduceIte]
          split_ifs with hcond
          · exfalso
            have : j = j₀ := by
              have h1 : j ≤ j₀ := by
                have := Nat.log_mono_right (b := 2) hcond.1
                rwa [Nat.log_pow (by norm_num)] at this
              have h2 : j₀ < j + 1 := by
                have hlt : 2 ^ j₀ < 2 ^ (j + 1) := lt_of_le_of_lt hj0_le hcond.2
                exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
              omega
            exact hj this
          · rfl
      rw [Finset.sum_congr rfl hterm]
      simp [hj0_mem]
    · simp only [h0, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : 0 < 2 ^ j := pow_pos (by norm_num) j
      split_ifs with hcond
      · omega
      · rfl
  have hE_ps_le : expect (fun x => (posSens f x : ℝ)) ≤
      ∑ j ∈ Finset.range (J + 1), 2 * (2 : ℝ) ^ j * p j := by
    simp_rw [p, ← expect_mul_left]
    rw [← expect_sum]
    refine expect_mono fun x => ?_
    by_cases h0 : 0 < posSens f x
    · set j₀ := Nat.log 2 (posSens f x)
      have hj0_le : 2 ^ j₀ ≤ posSens f x := Nat.pow_log_le_self 2 (by omega)
      have hj0_lt : posSens f x < 2 ^ (j₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hj0_mem : j₀ ∈ Finset.range (J + 1) := by
        rw [Finset.mem_range]; have : j₀ ≤ J := Nat.log_mono_right (hps_le_N x); omega
      have hterm_ge : (posSens f x : ℝ) ≤
          2 * (2 : ℝ) ^ j₀ * (if 2 ^ j₀ ≤ posSens f x ∧ posSens f x < 2 ^ (j₀ + 1) then (1 : ℝ) else 0) := by
        simp only [hj0_le, hj0_lt, and_self, ↓reduceIte, mul_one]
        have hltR : (posSens f x : ℝ) < ((2 ^ (j₀ + 1) : ℕ) : ℝ) := by exact_mod_cast hj0_lt
        push_cast at hltR
        rw [pow_succ] at hltR
        linarith only [hltR]
      exact le_trans hterm_ge (Finset.single_le_sum
        (f := fun j => 2 * (2 : ℝ) ^ j * if 2 ^ j ≤ posSens f x ∧ posSens f x < 2 ^ (j + 1) then 1 else 0)
        (fun j _ => by split_ifs <;> positivity) hj0_mem)
    · have hx0 : posSens f x = 0 := by omega
      rw [hx0, Nat.cast_zero]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  have hE_sqrt_le : expect (fun x => Real.sqrt (posSens f x : ℝ)) ≤
      ∑ j ∈ Finset.range (J + 1), 2 * (Real.sqrt 2) ^ j * p j := by
    simp_rw [p, ← expect_mul_left]
    rw [← expect_sum]
    refine expect_mono fun x => ?_
    by_cases h0 : 0 < posSens f x
    · set j₀ := Nat.log 2 (posSens f x)
      have hj0_le : 2 ^ j₀ ≤ posSens f x := Nat.pow_log_le_self 2 (by omega)
      have hj0_lt : posSens f x < 2 ^ (j₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hj0_mem : j₀ ∈ Finset.range (J + 1) := by
        rw [Finset.mem_range]; have : j₀ ≤ J := Nat.log_mono_right (hps_le_N x); omega
      have hsqrt_pow : Real.sqrt ((2 : ℝ) ^ (j₀ + 1)) = Real.sqrt 2 * (Real.sqrt 2) ^ j₀ := by
        induction j₀ with
        | zero => simp
        | succ k ih =>
          rw [pow_succ (2 : ℝ), Real.sqrt_mul (by positivity), ih, pow_succ (Real.sqrt 2)]
          ring
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hterm_ge : Real.sqrt (posSens f x : ℝ) ≤
          2 * (Real.sqrt 2) ^ j₀ * (if 2 ^ j₀ ≤ posSens f x ∧ posSens f x < 2 ^ (j₀ + 1) then (1 : ℝ) else 0) := by
        simp only [hj0_le, hj0_lt, and_self, ↓reduceIte, mul_one]
        have hltR : (posSens f x : ℝ) ≤ (2 : ℝ) ^ (j₀ + 1) := by
          have : (posSens f x : ℝ) < ((2 ^ (j₀ + 1) : ℕ) : ℝ) := by exact_mod_cast hj0_lt
          simpa using le_of_lt this
        calc
          Real.sqrt (posSens f x : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ (j₀ + 1)) := Real.sqrt_le_sqrt hltR
          _ = Real.sqrt 2 * (Real.sqrt 2) ^ j₀ := hsqrt_pow
          _ ≤ 2 * (Real.sqrt 2) ^ j₀ := mul_le_mul_of_nonneg_right hsq2 (by positivity)
      exact le_trans hterm_ge (Finset.single_le_sum
        (f := fun j => 2 * (Real.sqrt 2) ^ j * if 2 ^ j ≤ posSens f x ∧ posSens f x < 2 ^ (j + 1) then 1 else 0)
        (fun j _ => by split_ifs <;> positivity) hj0_mem)
    · have hx0 : posSens f x = 0 := by omega
      rw [hx0, Nat.cast_zero, Real.sqrt_zero]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  -- Proof by contradiction assuming no valid step works
  by_contra hnone
  push Not at hnone
  have hc1 : Ppos < η * M / Real.sqrt (n : ℝ) := by
    have h := hnone StepKind.case1 trivial (by unfold stepGain; positivity)
    rwa [hPpos_eq] at h
  have hc2 : ∀ j ≤ J, (n : ℝ) * L ^ 2 ≤ (2 : ℝ) ^ j →
      (2 : ℝ) ^ j * p j < η * Real.sqrt (n : ℝ) * L * M := by
    intro j hj h2j
    have hval : isValidStep n (StepKind.case2 j) := ⟨hj, h2j⟩
    have hpos : 0 < stepGain η n (StepKind.case2 j) := by unfold stepGain; positivity
    have h := hnone (StepKind.case2 j) hval hpos
    rw [(hp_eq j).1] at h
    unfold stepGain at h
    rwa [lt_div_iff₀ (by positivity), mul_comm] at h
  have hc3 : ∀ j ≤ J, (n : ℝ) * L / M ^ 4 < (2 : ℝ) ^ j → (2 : ℝ) ^ j < (n : ℝ) * L ^ 2 →
      (Real.sqrt 2) ^ j * p j < η * Real.sqrt L / (30000 * M) := by
    intro j hj hlo3 hhi3
    have hval : isValidStep n (StepKind.case3 j) := ⟨hj, hlo3, hhi3⟩
    have hpos : 0 < stepGain η n (StepKind.case3 j) := by unfold stepGain; positivity
    have h := hnone (StepKind.case3 j) hval hpos
    rw [(hp_eq j).2] at h
    dsimp only [stepGain] at h
    have hrew : η * Real.sqrt L / (30000 * M * (Real.sqrt 2) ^ j) =
        (η * Real.sqrt L / (30000 * M)) / (Real.sqrt 2) ^ j := by ring
    rw [hrew, lt_div_iff₀ (by positivity), mul_comm] at h
    exact h
  have hp_nn : ∀ j, 0 ≤ p j := fun j => expect_nonneg fun x => by split_ifs <;> norm_num
  -- Step 1: Total influence bound I <= sqrt n * L^6
  set I : ℝ := ∑ i : Fin N, infl f i
  have hI_nn : 0 ≤ I := Finset.sum_nonneg fun i _ => infl_nonneg f i
  have hI_le : I ≤ Real.sqrt (n : ℝ) * L ^ 6 := by
    have hI_eq : I = 2 * expect (fun x => (posSens f x : ℝ)) := total_infl_eq_two_expect_posSens f
    have hsum_split :
        ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j * p j ≤
          (n : ℝ) * L ^ 2 * Ppos + ((J + 1 : ℕ) : ℝ) * (η * Real.sqrt (n : ℝ) * L * M) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (J + 1)) (fun j => (2 : ℝ) ^ j < (n : ℝ) * L ^ 2)]
      apply add_le_add
      · calc
          ∑ j ∈ (Finset.range (J + 1)).filter (fun j => (2 : ℝ) ^ j < (n : ℝ) * L ^ 2), (2 : ℝ) ^ j * p j ≤
              ∑ j ∈ (Finset.range (J + 1)).filter (fun j => (2 : ℝ) ^ j < (n : ℝ) * L ^ 2), (n : ℝ) * L ^ 2 * p j := by
            refine Finset.sum_le_sum fun j hj => ?_
            exact mul_le_mul_of_nonneg_right (le_of_lt (Finset.mem_filter.mp hj).2) (hp_nn j)
          _ = (n : ℝ) * L ^ 2 * ∑ j ∈ (Finset.range (J + 1)).filter (fun j => (2 : ℝ) ^ j < (n : ℝ) * L ^ 2), p j := by
            rw [← Finset.mul_sum]
          _ ≤ (n : ℝ) * L ^ 2 * ∑ j ∈ Finset.range (J + 1), p j := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hp_nn j
          _ = (n : ℝ) * L ^ 2 * Ppos := by rw [hsum_p]
      · calc
          ∑ j ∈ (Finset.range (J + 1)).filter (fun j => ¬(2 : ℝ) ^ j < (n : ℝ) * L ^ 2), (2 : ℝ) ^ j * p j ≤
              ∑ j ∈ (Finset.range (J + 1)).filter (fun j => ¬(2 : ℝ) ^ j < (n : ℝ) * L ^ 2),
                η * Real.sqrt (n : ℝ) * L * M := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjr : j ∈ Finset.range (J + 1) := (Finset.mem_filter.mp hj).1
            have hjle : j ≤ J := by rw [Finset.mem_range] at hjr; omega
            have h2ge : (n : ℝ) * L ^ 2 ≤ (2 : ℝ) ^ j := not_lt.mp (Finset.mem_filter.mp hj).2
            exact le_of_lt (hc2 j hjle h2ge)
          _ ≤ ∑ _j ∈ Finset.range (J + 1), (η * Real.sqrt (n : ℝ) * L * M) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
          _ = ((J + 1 : ℕ) : ℝ) * (η * Real.sqrt (n : ℝ) * L * M) := by simp
    have hterm1 : (n : ℝ) * L ^ 2 * Ppos ≤ Real.sqrt (n : ℝ) * L ^ 2 * M := by
      have h1 : (n : ℝ) * L ^ 2 * Ppos ≤ (n : ℝ) * L ^ 2 * (η * M / Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_of_lt hc1) (by positivity)
      have hsn : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hn_pos).ne', Real.mul_self_sqrt hn_pos.le]
      have hrew : (n : ℝ) * L ^ 2 * (η * M / Real.sqrt (n : ℝ)) = η * (Real.sqrt (n : ℝ) * L ^ 2 * M) := by
        calc
          (n : ℝ) * L ^ 2 * (η * M / Real.sqrt (n : ℝ)) =
              η * (((n : ℝ) / Real.sqrt (n : ℝ)) * L ^ 2 * M) := by ring
          _ = η * (Real.sqrt (n : ℝ) * L ^ 2 * M) := by rw [hsn]
      rw [hrew] at h1
      have hnn : 0 ≤ Real.sqrt (n : ℝ) * L ^ 2 * M := by positivity
      nlinarith only [h1, hη1, hnn]
    have hterm2 : ((J + 1 : ℕ) : ℝ) * (η * Real.sqrt (n : ℝ) * L * M) ≤ 3 * Real.sqrt (n : ℝ) * L ^ 2 * M := by
      have h1 : ((J + 1 : ℕ) : ℝ) * (η * Real.sqrt (n : ℝ) * L * M) ≤
          (3 * L) * (η * Real.sqrt (n : ℝ) * L * M) :=
        mul_le_mul_of_nonneg_right hJ_le (by positivity)
      have hnn : 0 ≤ Real.sqrt (n : ℝ) * L ^ 2 * M := by positivity
      nlinarith only [h1, hη1, hnn]
    have hI_16 : I ≤ 16 * Real.sqrt (n : ℝ) * L ^ 2 * M := by
      have h2sum : ∑ j ∈ Finset.range (J + 1), 2 * (2 : ℝ) ^ j * p j =
          2 * ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j * p j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      linarith only [hI_eq, hE_ps_le, h2sum, hsum_split, hterm1, hterm2]
    have h16M : 16 * M ≤ L ^ 4 := by
      have hL1 : 200 ≤ L := hg.hL
      have hML : M ≤ L := hg.hM_le_L
      have hL2 : 200 ≤ L ^ 2 := by nlinarith only [hL1]
      have hL3 : 200 * L ≤ L ^ 3 := by nlinarith only [hL1, hL2]
      have hL4 : 200 * L ≤ L ^ 4 := by nlinarith only [hL1, hL3]
      nlinarith only [hL1, hML, hL4]
    have hsnL2 : 0 ≤ Real.sqrt (n : ℝ) * L ^ 2 := by positivity
    nlinarith only [hI_16, h16M, hsnL2]
  -- Step 2: Equal influences -> low-degree Fourier weight <= η / 4
  have hsum_infl32 : ∑ i : Fin N, (infl f i) ^ ((3 : ℝ) / 2) ≤
      2 * L ^ 9 / Real.sqrt (Real.sqrt (n : ℝ)) := by
    have heq_infl : ∀ i : Fin N, infl f i = I / (N : ℝ) := by
      intro i
      have hall : ∀ j : Fin N, infl f j = infl f i := fun j => infl_eq_of_symm hF j i
      have hIsum : I = (N : ℝ) * infl f i := by
        simp only [I]
        rw [Finset.sum_congr rfl fun j _ => hall j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hIsum, mul_div_cancel_left₀ _ (by positivity)]
    have hrpow32 : ∀ x : ℝ, 0 ≤ x → x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hxp, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
    have hN_sum : ∑ i : Fin N, (infl f i) ^ ((3 : ℝ) / 2) = I * Real.sqrt I / Real.sqrt (N : ℝ) := by
      simp_rw [heq_infl]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hrpow32 (I / (N : ℝ)) (by positivity), Real.sqrt_div hI_nn]
      have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      have hsN : (N : ℝ) / Real.sqrt (N : ℝ) = Real.sqrt (N : ℝ) := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hNposR).ne', Real.mul_self_sqrt hNposR.le]
      field_simp
    rw [hN_sum]
    have hsN_ge : (n : ℝ) / 2 ≤ Real.sqrt (N : ℝ) := by
      have : ((n : ℝ) / 2) ^ 2 ≤ (N : ℝ) := by nlinarith only [hN_ge]
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact this
    have hsI_le : Real.sqrt I ≤ Real.sqrt (Real.sqrt (n : ℝ)) * L ^ 3 := by
      calc
        Real.sqrt I ≤ Real.sqrt (Real.sqrt (n : ℝ) * L ^ 6) := Real.sqrt_le_sqrt hI_le
        _ = Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt ((L ^ 3) ^ 2) := by
          rw [Real.sqrt_mul (Real.sqrt_nonneg _)]; congr 2; ring
        _ = Real.sqrt (Real.sqrt (n : ℝ)) * L ^ 3 := by
          rw [Real.sqrt_sq (by positivity)]
    have hnum_le : I * Real.sqrt I ≤ (Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) * L ^ 9 := by
      have hmul := mul_le_mul hI_le hsI_le (Real.sqrt_nonneg _) (by positivity)
      linarith only [hmul]
    calc
      I * Real.sqrt I / Real.sqrt (N : ℝ) ≤
          ((Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) * L ^ 9) / ((n : ℝ) / 2) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hsN_ge
      _ = 2 * L ^ 9 / Real.sqrt (Real.sqrt (n : ℝ)) := by
        have h1 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have h2 : Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)) = Real.sqrt (n : ℝ) :=
          Real.mul_self_sqrt (Real.sqrt_nonneg _)
        have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hssn_ne : Real.sqrt (Real.sqrt (n : ℝ)) ≠ 0 :=
          (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)).ne'
        field_simp
        rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.mul_self_sqrt hn_pos.le]
  set d : ℕ := Nat.floor (L / 100)
  have hd_ge2 : 2 ≤ d := by
    have : (2 : ℝ) ≤ L / 100 := by linarith only [hg.hL]
    exact Nat.le_floor this
  have hd_pos : 1 ≤ d := by omega
  have hd_le : (d : ℝ) ≤ L / 100 := Nat.floor_le (by positivity)
  have hd_ge_L : L / 200 ≤ (d : ℝ) := by
    have hlt : L / 100 < (d : ℝ) + 1 := Nat.lt_floor_add_one (L / 100)
    linarith only [hlt, hg.hL]
  have hlow_W :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ d),
        (fhat (boolToReal f) S) ^ 2 ≤ η / 4 := by
    have hld := low_degree_tail_bound f d hd_pos
    have h3_le : (3 : ℝ) ^ (d - 1) ≤ Real.exp ((1 / 50 : ℝ) * L) := by
      have h3e : (3 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith only [h1, h2]
      calc
        (3 : ℝ) ^ (d - 1) ≤ (3 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1)
        _ ≤ (Real.exp 2) ^ d := pow_le_pow_left₀ (by norm_num) h3e d
        _ = Real.exp ((d : ℝ) * 2) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((1 / 50 : ℝ) * L) := Real.exp_le_exp.mpr (by linarith only [hd_le])
    have hssn_eq : Real.sqrt (Real.sqrt (n : ℝ)) = Real.exp ((1 / 4 : ℝ) * L) := by
      have h1 : (Real.exp ((1 / 4 : ℝ) * L)) ^ 2 = Real.exp ((1 / 2 : ℝ) * L) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h2 : (Real.exp ((1 / 2 : ℝ) * L)) ^ 2 = (n : ℝ) := by
        rw [sq, ← Real.exp_add]
        have : (1 / 2 : ℝ) * L + (1 / 2 : ℝ) * L = L := by ring
        rw [this, Real.exp_log hn_pos]
      have hs1 : Real.sqrt (n : ℝ) = Real.exp ((1 / 2 : ℝ) * L) := by
        rw [← h2, Real.sqrt_sq (Real.exp_pos _).le]
      rw [hs1, ← h1, Real.sqrt_sq (Real.exp_pos _).le]
    calc
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => 1 ≤ S.card ∧ S.card ≤ d),
          (fhat (boolToReal f) S) ^ 2 ≤
          ((3 : ℝ) ^ (d - 1) / 4) * ∑ i : Fin N, (infl f i) ^ ((3 : ℝ) / 2) := hld
      _ ≤ (Real.exp ((1 / 50 : ℝ) * L) / 4) * (2 * L ^ 9 / Real.exp ((1 / 4 : ℝ) * L)) := by
        rw [← hssn_eq]
        exact mul_le_mul (div_le_div_of_nonneg_right h3_le (by norm_num)) hsum_infl32
          (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (infl_nonneg f i) _) (by positivity)
      _ = (1 / 2 : ℝ) * L ^ 9 * Real.exp (-((23 / 100 : ℝ) * L)) := by
        rw [show (Real.exp ((1 / 50 : ℝ) * L) / 4) * (2 * L ^ 9 / Real.exp ((1 / 4 : ℝ) * L)) =
          (1 / 2 : ℝ) * L ^ 9 * (Real.exp ((1 / 50 : ℝ) * L) / Real.exp ((1 / 4 : ℝ) * L)) by ring]
        rw [← Real.exp_sub]
        congr 2
        ring
      _ ≤ η / 4 := hg.htail
  -- Step 3: Variance - low weight -> high weight >= η / 4 -> E[sqrt posSens] >= η sqrt L / 1440
  have hhigh_W :
      η / 4 ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => d ≤ S.card),
        (fhat (boolToReal f) S) ^ 2 := by
    have hvar_eq : expect (fun x => (boolToReal f x) ^ 2) - (expect (boolToReal f)) ^ 2 =
        mu F * (1 - mu F) := by
      have hsq : (fun x => (boolToReal f x) ^ 2) = boolToReal f := by
        ext x; unfold boolToReal; cases f x <;> norm_num
      rw [hsq, expect_familyBool]
      unfold mu
      rw [div_eq_mul_inv]
      ring
    have hvar_ge : η / 2 ≤ mu F * (1 - mu F) := by
      have : η * (1 - η) ≤ mu F * (1 - mu F) := by
        have h1 : 0 ≤ (mu F - η) * (1 - η - mu F) :=
          mul_nonneg (by linarith only [hlo]) (by linarith only [hhi])
        nlinarith only [h1]
      nlinarith only [this, hη0, hη1]
    have hvar_split :
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅, (fhat (boolToReal f) S) ^ 2 ≤
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ d),
            (fhat (boolToReal f) S) ^ 2 +
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => d ≤ S.card),
            (fhat (boolToReal f) S) ^ 2 := by
      have hsub : (Finset.univ : Finset (Finset (Fin N))).erase ∅ ⊆
          (Finset.univ.filter (fun S : Finset (Fin N) => 1 ≤ S.card ∧ S.card ≤ d)) ∪
          (Finset.univ.filter (fun S : Finset (Fin N) => d ≤ S.card)) := by
        intro S hS
        have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hle : S.card ≤ d
        · left; exact ⟨Finset.mem_univ _, hpos, hle⟩
        · right; exact ⟨Finset.mem_univ _, by omega⟩
      calc
        ∑ S ∈ Finset.univ.erase ∅, (fhat (boolToReal f) S) ^ 2 ≤
            ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin N) => 1 ≤ S.card ∧ S.card ≤ d)) ∪
              (Finset.univ.filter (fun S : Finset (Fin N) => d ≤ S.card)), (fhat (boolToReal f) S) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
        _ ≤ _ := sum_union_le_of_nonneg (fun S => sq_nonneg (fhat (boolToReal f) S))
    have hv := variance_eq (boolToReal f)
    linarith only [hv, hvar_eq, hvar_ge, hvar_split, hlow_W]
  have htal := high_weight_le_posSens f d hd_pos
  have hsqrt_d : Real.sqrt L / 15 ≤ Real.sqrt (d : ℝ) := by
    have : (Real.sqrt L / 15) ^ 2 ≤ (d : ℝ) := by
      rw [div_pow, Real.sq_sqrt hL_pos.le]
      linarith only [hd_ge_L, hL_pos]
    exact Real.le_sqrt_of_sq_le this
  have hE_sqrt_ge : η * Real.sqrt L / 1440 ≤ expect (fun x => Real.sqrt (posSens f x : ℝ)) := by
    have h1 : η / 4 ≤ (24 / Real.sqrt (d : ℝ)) * expect (fun x => Real.sqrt (posSens f x : ℝ)) :=
      le_trans hhigh_W htal
    have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd_pos)
    have h2 : (η / 4) * Real.sqrt (d : ℝ) ≤ 24 * expect (fun x => Real.sqrt (posSens f x : ℝ)) := by
      have := mul_le_mul_of_nonneg_right h1 hsd_pos.le
      rw [mul_assoc, mul_comm (expect _), ← mul_assoc, div_mul_cancel₀ _ hsd_pos.ne'] at this
      linarith only [this]
    have h3 : (η / 4) * (Real.sqrt L / 15) ≤ (η / 4) * Real.sqrt (d : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt_d (by positivity)
    linarith only [h2, h3]
  have hsum_sqrt_ge : η * Real.sqrt L / 2880 ≤
      ∑ j ∈ Finset.range (J + 1), (Real.sqrt 2) ^ j * p j := by
    have h2s : ∑ j ∈ Finset.range (J + 1), 2 * (Real.sqrt 2) ^ j * p j =
        2 * ∑ j ∈ Finset.range (J + 1), (Real.sqrt 2) ^ j * p j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    linarith only [hE_sqrt_ge, hE_sqrt_le, h2s]
  -- Step 4: Bound Low, High, and Mid ranges to get contradiction
  set S_lo := (Finset.range (J + 1)).filter (fun j => (2 : ℝ) ^ j ≤ (n : ℝ) * L / M ^ 4)
  set S_hi := (Finset.range (J + 1)).filter (fun j => (n : ℝ) * L ^ 2 ≤ (2 : ℝ) ^ j)
  set S_mid := (Finset.range (J + 1)).filter (fun j =>
    (n : ℝ) * L / M ^ 4 < (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < (n : ℝ) * L ^ 2)
  have hsq2_pow : ∀ j : ℕ, ((Real.sqrt 2) ^ j) ^ 2 = (2 : ℝ) ^ j := by
    intro j
    rw [← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hlo_bound : ∑ j ∈ S_lo, (Real.sqrt 2) ^ j * p j ≤ η * Real.sqrt L / 10000 := by
    calc
      ∑ j ∈ S_lo, (Real.sqrt 2) ^ j * p j ≤
          ∑ j ∈ S_lo, (Real.sqrt (n : ℝ) * Real.sqrt L / M ^ 2) * p j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h2j : (2 : ℝ) ^ j ≤ (n : ℝ) * L / M ^ 4 := (Finset.mem_filter.mp hj).2
        have hsq : (Real.sqrt 2) ^ j ≤ Real.sqrt (n : ℝ) * Real.sqrt L / M ^ 2 := by
          have : ((Real.sqrt 2) ^ j) ^ 2 ≤ (Real.sqrt (n : ℝ) * Real.sqrt L / M ^ 2) ^ 2 := by
            rw [hsq2_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hL_pos.le]
            have : (M ^ 2) ^ 2 = M ^ 4 := by ring
            rw [this]
            exact h2j
          exact le_of_sq_le_sq this (by positivity)
        exact mul_le_mul_of_nonneg_right hsq (hp_nn j)
      _ = (Real.sqrt (n : ℝ) * Real.sqrt L / M ^ 2) * ∑ j ∈ S_lo, p j := by rw [← Finset.mul_sum]
      _ ≤ (Real.sqrt (n : ℝ) * Real.sqrt L / M ^ 2) * Ppos := by
        rw [← hsum_p]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hp_nn j)
          (by positivity)
      _ ≤ (Real.sqrt (n : ℝ) * Real.sqrt L / M ^ 2) * (η * M / Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_of_lt hc1) (by positivity)
      _ = η * Real.sqrt L / M := by
        have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hM_ne : M ≠ 0 := hM_pos.ne'
        field_simp
      _ ≤ η * Real.sqrt L / 10000 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hg.hM
  have hhi_bound : ∑ j ∈ S_hi, (Real.sqrt 2) ^ j * p j ≤ η * Real.sqrt L / 10000 := by
    by_cases hne : S_hi.Nonempty
    · set j₀ := S_hi.min' hne
      have hj₀_mem : j₀ ∈ S_hi := Finset.min'_mem S_hi hne
      have hj₀_ge : (n : ℝ) * L ^ 2 ≤ (2 : ℝ) ^ j₀ := (Finset.mem_filter.mp hj₀_mem).2
      have hj₀_sq : Real.sqrt (n : ℝ) * L ≤ (Real.sqrt 2) ^ j₀ := by
        have : (Real.sqrt (n : ℝ) * L) ^ 2 ≤ ((Real.sqrt 2) ^ j₀) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hn_pos.le, hsq2_pow]; exact hj₀_ge
        exact le_of_sq_le_sq this (by positivity)
      have hterm : ∀ j ∈ S_hi,
          (Real.sqrt 2) ^ j * p j ≤
            ((Real.sqrt 2)⁻¹) ^ (j - j₀) * (η * M) := by
        intro j hj
        have hjr : j ∈ Finset.range (J + 1) := (Finset.mem_filter.mp hj).1
        have hjle : j ≤ J := by rw [Finset.mem_range] at hjr; omega
        have h2j : (n : ℝ) * L ^ 2 ≤ (2 : ℝ) ^ j := (Finset.mem_filter.mp hj).2
        have hj_ge : j₀ ≤ j := Finset.min'_le S_hi j hj
        have hrew : (Real.sqrt 2) ^ j * p j = ((Real.sqrt 2) ^ j)⁻¹ * ((2 : ℝ) ^ j * p j) := by
          have h2eq : (2 : ℝ) ^ j = (Real.sqrt 2) ^ j * (Real.sqrt 2) ^ j := by
            rw [← sq, hsq2_pow]
          rw [h2eq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
        have hpow_split : ((Real.sqrt 2) ^ j)⁻¹ =
            ((Real.sqrt 2) ^ j₀)⁻¹ * ((Real.sqrt 2)⁻¹) ^ (j - j₀) := by
          have hj_eq : j = j₀ + (j - j₀) := (Nat.add_sub_of_le hj_ge).symm
          conv_lhs => rw [hj_eq, pow_add, mul_inv]
          congr 1
          exact (inv_pow (Real.sqrt 2) (j - j₀)).symm
        rw [hrew, hpow_split]
        have hinv_le : ((Real.sqrt 2) ^ j₀)⁻¹ ≤ (Real.sqrt (n : ℝ) * L)⁻¹ :=
          inv_anti₀ (by positivity) hj₀_sq
        calc
          ((Real.sqrt 2) ^ j₀)⁻¹ * ((Real.sqrt 2)⁻¹) ^ (j - j₀) * ((2 : ℝ) ^ j * p j) ≤
              (Real.sqrt (n : ℝ) * L)⁻¹ * ((Real.sqrt 2)⁻¹) ^ (j - j₀) *
                (η * Real.sqrt (n : ℝ) * L * M) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hinv_le (by positivity))
              (le_of_lt (hc2 j hjle h2j)) (mul_nonneg (by positivity) (hp_nn j)) (by positivity)
          _ = ((Real.sqrt 2)⁻¹) ^ (j - j₀) * (η * M) := by
            have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
            have hL_ne : L ≠ 0 := hL_pos.ne'
            field_simp
      have hsum_geom : ∑ j ∈ S_hi, ((Real.sqrt 2)⁻¹) ^ (j - j₀) ≤ 4 := by
        have hbij : ∑ j ∈ S_hi, ((Real.sqrt 2)⁻¹) ^ (j - j₀) =
            ∑ k ∈ S_hi.image (fun j => j - j₀), ((Real.sqrt 2)⁻¹) ^ k := by
          symm
          refine Finset.sum_image fun a ha b hb hab => ?_
          have ha' : j₀ ≤ a := Finset.min'_le S_hi a ha
          have hb' : j₀ ≤ b := Finset.min'_le S_hi b hb
          omega
        rw [hbij]
        have hsub : S_hi.image (fun j => j - j₀) ⊆ Finset.range (J + 1) := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          have hjr : j ∈ Finset.range (J + 1) := (Finset.mem_filter.mp hj).1
          rw [Finset.mem_range] at hjr ⊢
          omega
        exact le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
          (geom_sum_inv_sqrt_two (J + 1))
      calc
        ∑ j ∈ S_hi, (Real.sqrt 2) ^ j * p j ≤
            ∑ j ∈ S_hi, ((Real.sqrt 2)⁻¹) ^ (j - j₀) * (η * M) := Finset.sum_le_sum hterm
        _ = (∑ j ∈ S_hi, ((Real.sqrt 2)⁻¹) ^ (j - j₀)) * (η * M) := by rw [← Finset.sum_mul]
        _ ≤ 4 * (η * M) := mul_le_mul_of_nonneg_right hsum_geom (by positivity)
        _ = η * (4 * M) := by ring
        _ ≤ η * (Real.sqrt L / 10000) := mul_le_mul_of_nonneg_left hg.hM_sqrtL hη0.le
        _ = η * Real.sqrt L / 10000 := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  have hmid_ge : η * Real.sqrt L / 7000 ≤ ∑ j ∈ S_mid, (Real.sqrt 2) ^ j * p j := by
    have hcover : Finset.range (J + 1) ⊆ S_lo ∪ (S_mid ∪ S_hi) := by
      intro j hj
      simp only [S_lo, S_mid, S_hi, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : (2 : ℝ) ^ j ≤ (n : ℝ) * L / M ^ 4
      · left; exact ⟨hj, h1⟩
      · by_cases h2 : (n : ℝ) * L ^ 2 ≤ (2 : ℝ) ^ j
        · right; right; exact ⟨hj, h2⟩
        · right; left; exact ⟨hj, not_le.mp h1, not_le.mp h2⟩
    have hsum_le :
        ∑ j ∈ Finset.range (J + 1), (Real.sqrt 2) ^ j * p j ≤
          ∑ j ∈ S_lo, (Real.sqrt 2) ^ j * p j +
          ∑ j ∈ S_mid, (Real.sqrt 2) ^ j * p j +
          ∑ j ∈ S_hi, (Real.sqrt 2) ^ j * p j := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (Real.sqrt 2) ^ j * p j)
        hcover fun j _ _ => mul_nonneg (by positivity) (hp_nn j)
      have h2 := sum_union_le_of_nonneg (s₁ := S_lo) (s₂ := S_mid ∪ S_hi) (f := fun j => (Real.sqrt 2) ^ j * p j)
        (fun j => mul_nonneg (by positivity) (hp_nn j))
      have h3 := sum_union_le_of_nonneg (s₁ := S_mid) (s₂ := S_hi) (f := fun j => (Real.sqrt 2) ^ j * p j)
        (fun j => mul_nonneg (by positivity) (hp_nn j))
      linarith only [h1, h2, h3]
    have hηsL : 0 < η * Real.sqrt L := by positivity
    linarith only [hsum_sqrt_ge, hsum_le, hlo_bound, hhi_bound, hηsL]
  have hmid_card : (S_mid.card : ℝ) ≤ 4 * M := by
    by_cases hne : S_mid.Nonempty
    · set j₁ := S_mid.min' hne
      set j₂ := S_mid.max' hne
      have hj₁_mem : j₁ ∈ S_mid := Finset.min'_mem S_mid hne
      have hj₂_mem : j₂ ∈ S_mid := Finset.max'_mem S_mid hne
      have hlo1 : (n : ℝ) * L / M ^ 4 < (2 : ℝ) ^ j₁ := (Finset.mem_filter.mp hj₁_mem).2.1
      have hhi2 : (2 : ℝ) ^ j₂ < (n : ℝ) * L ^ 2 := (Finset.mem_filter.mp hj₂_mem).2.2
      have hj12 : j₁ ≤ j₂ := Finset.min'_le S_mid j₂ hj₂_mem
      have hratio : (2 : ℝ) ^ (j₂ - j₁) < L ^ 2 := by
        have h1 : (2 : ℝ) ^ (j₂ - j₁) * (2 : ℝ) ^ j₁ = (2 : ℝ) ^ j₂ := by
          rw [← pow_add, Nat.sub_add_cancel hj12]
        have h2 : (2 : ℝ) ^ (j₂ - j₁) * ((n : ℝ) * L / M ^ 4) < (n : ℝ) * L ^ 2 := by
          calc
            (2 : ℝ) ^ (j₂ - j₁) * ((n : ℝ) * L / M ^ 4) < (2 : ℝ) ^ (j₂ - j₁) * (2 : ℝ) ^ j₁ :=
              mul_lt_mul_of_pos_left hlo1 (by positivity)
            _ = (2 : ℝ) ^ j₂ := h1
            _ < (n : ℝ) * L ^ 2 := hhi2
        have h3 : (2 : ℝ) ^ (j₂ - j₁) < L * M ^ 4 := by
          have hpos : 0 < (n : ℝ) * L / M ^ 4 := by positivity
          have : (2 : ℝ) ^ (j₂ - j₁) < ((n : ℝ) * L ^ 2) / ((n : ℝ) * L / M ^ 4) :=
            (lt_div_iff₀ hpos).mpr h2
          have hrew : ((n : ℝ) * L ^ 2) / ((n : ℝ) * L / M ^ 4) = L * M ^ 4 := by
            have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
            have hL0 : L ≠ 0 := hL_pos.ne'
            have hM0 : M ≠ 0 := hM_pos.ne'
            field_simp
          rwa [hrew] at this
        have h4 : L * M ^ 4 ≤ L ^ 2 := by nlinarith only [hg.hM4_le_L, hL_pos]
        linarith only [h3, h4]
      have hlog : ((j₂ - j₁ : ℕ) : ℝ) * Real.log 2 < 2 * M := by
        have := Real.log_lt_log (by positivity) hratio
        rw [Real.log_pow, Real.log_pow] at this
        simpa [M] using this
      have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hdiff : ((j₂ - j₁ : ℕ) : ℝ) ≤ 3 * M := by nlinarith only [hlog, hlog2]
      have hsub : S_mid ⊆ Finset.Icc j₁ j₂ := by
        intro j hj
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le S_mid j hj, Finset.le_max' S_mid j hj⟩
      have hcard_le : S_mid.card ≤ j₂ - j₁ + 1 := by
        have := Finset.card_le_card hsub
        rw [Nat.card_Icc] at this
        omega
      have hcardR : (S_mid.card : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) + 1 := by
        have : (S_mid.card : ℝ) ≤ ((j₂ - j₁ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
        simpa using this
      linarith only [hcardR, hdiff, hg.hM]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hmid_le : ∑ j ∈ S_mid, (Real.sqrt 2) ^ j * p j ≤ η * Real.sqrt L / 7500 := by
    calc
      ∑ j ∈ S_mid, (Real.sqrt 2) ^ j * p j ≤
          ∑ _j ∈ S_mid, (η * Real.sqrt L / (30000 * M)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjr : j ∈ Finset.range (J + 1) := (Finset.mem_filter.mp hj).1
        have hjle : j ≤ J := by rw [Finset.mem_range] at hjr; omega
        have hcond := (Finset.mem_filter.mp hj).2
        exact le_of_lt (hc3 j hjle hcond.1 hcond.2)
      _ = (S_mid.card : ℝ) * (η * Real.sqrt L / (30000 * M)) := by simp
      _ ≤ (4 * M) * (η * Real.sqrt L / (30000 * M)) :=
        mul_le_mul_of_nonneg_right hmid_card (by positivity)
      _ = η * Real.sqrt L / 7500 := by
        have hM0 : M ≠ 0 := hM_pos.ne'
        field_simp; ring
  have hηsL : 0 < η * Real.sqrt L := by positivity
  linarith only [hmid_ge, hmid_le, hηsL]

private lemma card_le_two_pow_choose {n : ℕ} (F : Finset (SimpleGraph (Fin n))) :
    F.card ≤ 2 ^ (n.choose 2) := by
  calc
    F.card ≤ Fintype.card (SimpleGraph (Fin n)) := Finset.card_le_univ F
    _ = Fintype.card (Fin (n.choose 2) → Bool) := Fintype.card_congr (graphEquiv n)
    _ = 2 ^ (n.choose 2) := by simp

private lemma exists_expansion_steps {η rStep : ℝ} {n : ℕ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hg : GoodN η rStep n) {target : ℝ} (htarget : target ≤ 1 - η) :
    ∀ (m : ℕ) (F : Finset (SimpleGraph (Fin n))),
      2 ^ (n.choose 2) - F.card ≤ m →
      IsSymmFamily F →
      η ≤ mu F →
      mu F < target →
      ∃ (steps : List StepKind) (k_last : StepKind),
        (∀ k ∈ steps, isValidStep n k) ∧
        (steps.map (stepGain η n)).sum ≤ mu (applySteps F steps) - mu F ∧
        mu (applySteps F steps) < target ∧
        target ≤ mu (nextSet (applySteps F steps) k_last) := by
  intro m
  induction m with
  | zero =>
    intro F hm _ _ hlt
    have hcard : F.card = 2 ^ (n.choose 2) := by
      have hle := card_le_two_pow_choose F
      omega
    have hmu1 : mu F = 1 := by
      unfold mu
      rw [hcard, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
    linarith only [hmu1, hlt, htarget, hη0]
  | succ m ih =>
    intro F hm hF hlo hlt
    have hhi : mu F ≤ 1 - η := le_trans (le_of_lt hlt) htarget
    rcases symm_trichotomy hη0 hη1 hg hF hlo hhi with ⟨k, hval, hpos, hgain⟩
    set F₁ := nextSet F k
    have hF₁_symm : IsSymmFamily F₁ := nextSet_symm hF k
    have hmu_lt : mu F < mu F₁ := by linarith only [hpos, hgain]
    have hlo₁ : η ≤ mu F₁ := le_trans hlo (le_of_lt hmu_lt)
    by_cases hreach : target ≤ mu F₁
    · refine ⟨[], k, fun _ h => absurd h (List.not_mem_nil), ?_, ?_, ?_⟩
      · simp [applySteps]
      · simpa [applySteps] using hlt
      · simpa [applySteps] using hreach
    · have hcard_lt : F.card < F₁.card := by
        unfold mu at hmu_lt
        have hdiv : (F.card : ℝ) < (F₁.card : ℝ) := by
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n.choose 2) := by positivity
          exact (div_lt_div_iff_of_pos_right h2pos).mp hmu_lt
        exact_mod_cast hdiv
      have hm₁ : 2 ^ (n.choose 2) - F₁.card ≤ m := by
        have hle := card_le_two_pow_choose F₁
        omega
      rcases ih F₁ hm₁ hF₁_symm hlo₁ (not_le.mp hreach) with
        ⟨steps', k_last, hval', hsum', hlt', hreach'⟩
      refine ⟨k :: steps', k_last, ?_, ?_, ?_, ?_⟩
      · intro k' hk'
        rcases List.mem_cons.mp hk' with rfl | hk'
        · exact hval
        · exact hval' k' hk'
      · have hfold : applySteps F (k :: steps') = applySteps F₁ steps' := rfl
        rw [hfold, List.map_cons, List.sum_cons]
        linarith only [hgain, hsum']
      · simpa [applySteps] using hlt'
      · simpa [applySteps] using hreach'

private lemma count_mul_le_sum_map {α : Type*} [DecidableEq α] (l : List α) (g : α → ℝ)
    (hg : ∀ x ∈ l, 0 ≤ g x) (a : α) :
    (l.count a : ℝ) * g a ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxs : ∀ y ∈ xs, 0 ≤ g y := fun y hy => hg y (List.mem_cons_of_mem x hy)
    have hx : 0 ≤ g x := hg x (List.mem_cons_self)
    have hih := ih hxs
    rw [List.map_cons, List.sum_cons, List.count_cons]
    by_cases hxa : x = a
    · subst hxa
      simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      linarith only [hih]
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_zero, add_zero]
      linarith only [hih, hx]

private noncomputable def graphBall {n : ℕ} (F : Finset (SimpleGraph (Fin n))) (r : ℝ) :
    Finset (SimpleGraph (Fin n)) :=
  (Finset.univ : Finset (SimpleGraph (Fin n))).filter
    (fun G => ∃ G' ∈ F, ∀ v : Fin n, (diffDeg G G' v : ℝ) ≤ r)

private lemma diffDeg_comap {n : ℕ} (σ : Equiv.Perm (Fin n)) (G G' : SimpleGraph (Fin n))
    (v : Fin n) :
    diffDeg (G.comap σ) (G'.comap σ) v = diffDeg G G' (σ v) := by
  unfold diffDeg
  refine Finset.card_bij (fun w _ => σ w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.comap_adj] at hw ⊢
    exact hw
  · intro w₁ _ w₂ _ heq
    exact σ.injective heq
  · intro w hw
    refine ⟨σ.symm w, ?_, σ.apply_symm_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.comap_adj,
      Equiv.apply_symm_apply] at hw ⊢
    exact hw

private lemma graphBall_symm {n : ℕ} {F : Finset (SimpleGraph (Fin n))} (hF : IsSymmFamily F)
    (r : ℝ) : IsSymmFamily (graphBall F r) := by
  have hfwd : ∀ (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)),
      G ∈ graphBall F r → G.comap σ ∈ graphBall F r := by
    intro σ G hG
    rcases (Finset.mem_filter.mp hG).2 with ⟨G', hG'F, hdeg⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, G'.comap σ, (hF σ G').mp hG'F, fun v => ?_⟩
    rw [diffDeg_comap]
    exact hdeg (σ v)
  intro σ G
  constructor
  · exact hfwd σ G
  · intro hcomap
    have hback := hfwd σ.symm (G.comap σ) hcomap
    have heq : (G.comap σ).comap σ.symm = G := by
      ext u v
      simp
    rwa [heq] at hback

private lemma subset_graphBall_of_nonneg {n : ℕ} (F : Finset (SimpleGraph (Fin n))) {r : ℝ}
    (hr : 0 ≤ r) : F ⊆ graphBall F r := by
  intro G hG
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, G, hG, fun v => ?_⟩
  rw [diffDeg_self, Nat.cast_zero]
  exact hr

private lemma graphBall_graphBall_subset {n : ℕ} (F : Finset (SimpleGraph (Fin n))) (r₁ r₂ : ℝ) :
    graphBall (graphBall F r₁) r₂ ⊆ graphBall F (r₁ + r₂) := by
  intro G hG
  rcases (Finset.mem_filter.mp hG).2 with ⟨G₁, hG₁, hdeg₂⟩
  rcases (Finset.mem_filter.mp hG₁).2 with ⟨G₀, hG₀, hdeg₁⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, G₀, hG₀, fun v => ?_⟩
  have htri : (diffDeg G G₀ v : ℝ) ≤ (diffDeg G G₁ v : ℝ) + (diffDeg G₁ G₀ v : ℝ) := by
    exact_mod_cast diffDeg_triangle G G₁ G₀ v
  linarith only [htri, hdeg₁ v, hdeg₂ v]

private lemma mu_mono {n : ℕ} {F₁ F₂ : Finset (SimpleGraph (Fin n))} (h : F₁ ⊆ F₂) :
    mu F₁ ≤ mu F₂ := by
  unfold mu
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card h) (by positivity)

private lemma additive_boost {η rStep : ℝ} {n : ℕ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hr : 0 < rStep) (hg : GoodN η rStep n)
    {F₀ : Finset (SimpleGraph (Fin n))} (hF₀ : IsSymmFamily F₀) (hlo : η ≤ mu F₀) :
    min (mu F₀ + η) (1 - η) ≤ mu (graphBall F₀ (rStep * Real.sqrt (n : ℝ))) := by
  set target : ℝ := min (mu F₀ + η) (1 - η)
  by_cases hdone : target ≤ mu F₀
  · exact le_trans hdone (mu_mono (subset_graphBall_of_nonneg F₀ (by positivity)))
  have hlt : mu F₀ < target := not_le.mp hdone
  have htarget_le : target ≤ 1 - η := min_le_right _ _
  rcases exists_expansion_steps hη0 hη1 hg htarget_le (2 ^ (n.choose 2) - F₀.card) F₀ le_rfl hF₀ hlo hlt
    with ⟨steps, k_last, hval, hsum_le, hlt_steps, hreach⟩
  have hsum_eta : (steps.map (stepGain η n)).sum ≤ η := by
    have ht1 : target ≤ mu F₀ + η := min_le_left _ _
    linarith only [hsum_le, hlt_steps, ht1]
  set N : ℕ := n.choose 2
  set L : ℝ := Real.log (n : ℝ)
  set M : ℝ := Real.log L
  set J : ℕ := Nat.log 2 N
  have hn_ge1 : 1 ≤ n := by have := hg.hn; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by have := hg.hn; exact_mod_cast (by omega : 0 < n)
  have hL_pos : 0 < L := by linarith only [hg.hL]
  have hM_pos : 0 < M := by linarith only [hg.hM]
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hN_pos : 0 < N := by
    have h1 : 2 * N = n * (n - 1) := by
      have := Nat.choose_two_right n
      have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      omega
    have h2 : 100 * 99 ≤ n * (n - 1) := by
      have := hg.hn
      exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hJ_le : ((J + 1 : ℕ) : ℝ) ≤ 3 * L := by
    have h2J : (2 : ℕ) ^ J ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hN_le : N ≤ n ^ 2 := by
      calc
        N = n * (n - 1) / 2 := Nat.choose_two_right n
        _ ≤ n * (n - 1) := Nat.div_le_self _ _
        _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        _ = n ^ 2 := by ring
    have h2J_le : ((2 : ℝ) ^ J) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast (le_trans h2J hN_le)
    have hlog : (J : ℝ) * Real.log 2 ≤ 2 * L := by
      have := Real.log_le_log (by positivity) h2J_le
      rw [Real.log_pow, Real.log_pow] at this
      simpa [L] using this
    have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hJ_bound : (J : ℝ) ≤ (200 / 69 : ℝ) * L := by nlinarith only [hlog, hlog2]
    push_cast
    linarith only [hJ_bound, hg.hL]
  have hgain_nn : ∀ k ∈ steps, 0 ≤ stepGain η n k := by
    intro k _
    cases k <;> dsimp only [stepGain] <;> positivity
  let D : StepKind → ℕ
    | StepKind.case1 => Nat.floor (Real.sqrt (n : ℝ) / M)
    | StepKind.case2 _ => Nat.ceil (2 * Real.sqrt (n : ℝ) / (L * M))
    | StepKind.case3 _ => Nat.ceil (60000 * M ^ 3 * Real.sqrt (n : ℝ) / L)
  have hD_case1 : steps.count StepKind.case1 ≤ D StepKind.case1 := by
    have h1 := count_mul_le_sum_map steps (stepGain η n) hgain_nn StepKind.case1
    dsimp only [stepGain] at h1
    have h2 : (steps.count StepKind.case1 : ℝ) * (η * M / Real.sqrt (n : ℝ)) ≤ η :=
      le_trans h1 hsum_eta
    have h3 : (steps.count StepKind.case1 : ℝ) ≤ Real.sqrt (n : ℝ) / M := by
      have hpos : 0 < η * M / Real.sqrt (n : ℝ) := by positivity
      have hdiv : (steps.count StepKind.case1 : ℝ) ≤ η / (η * M / Real.sqrt (n : ℝ)) :=
        (le_div_iff₀ hpos).mpr h2
      have hrew : η / (η * M / Real.sqrt (n : ℝ)) = Real.sqrt (n : ℝ) / M := by
        have hηne : η ≠ 0 := hη0.ne'
        have hMne : M ≠ 0 := hM_pos.ne'
        have hsne : Real.sqrt (n : ℝ) ≠ 0 := hsn_pos.ne'
        field_simp
      rwa [hrew] at hdiv
    exact Nat.le_floor h3
  have hD_case2 : ∀ j, 2 * n * steps.count (StepKind.case2 j) ≤ 2 ^ j * D (StepKind.case2 j) := by
    intro j
    by_cases hmem : StepKind.case2 j ∈ steps
    · have h1 := count_mul_le_sum_map steps (stepGain η n) hgain_nn (StepKind.case2 j)
      dsimp only [stepGain] at h1
      have h2 : (steps.count (StepKind.case2 j) : ℝ) *
          (η * Real.sqrt (n : ℝ) * L * M / (2 : ℝ) ^ j) ≤ η := le_trans h1 hsum_eta
      have h3 : (steps.count (StepKind.case2 j) : ℝ) ≤ (2 : ℝ) ^ j / (Real.sqrt (n : ℝ) * L * M) := by
        have hpos : 0 < η * Real.sqrt (n : ℝ) * L * M / (2 : ℝ) ^ j := by positivity
        have hdiv := (le_div_iff₀ hpos).mpr h2
        have hrew : η / (η * Real.sqrt (n : ℝ) * L * M / (2 : ℝ) ^ j) =
            (2 : ℝ) ^ j / (Real.sqrt (n : ℝ) * L * M) := by
          have hηne : η ≠ 0 := hη0.ne'
          have hsne : Real.sqrt (n : ℝ) ≠ 0 := hsn_pos.ne'
          have hLne : L ≠ 0 := hL_pos.ne'
          have hMne : M ≠ 0 := hM_pos.ne'
          field_simp
        rwa [hrew] at hdiv
      have h4 : (2 : ℝ) * (n : ℝ) * (steps.count (StepKind.case2 j) : ℝ) ≤
          (2 : ℝ) ^ j * (D (StepKind.case2 j) : ℝ) := by
        have hceil : 2 * Real.sqrt (n : ℝ) / (L * M) ≤ (D (StepKind.case2 j) : ℝ) :=
          Nat.le_ceil _
        calc
          (2 : ℝ) * (n : ℝ) * (steps.count (StepKind.case2 j) : ℝ) ≤
              (2 : ℝ) * (n : ℝ) * ((2 : ℝ) ^ j / (Real.sqrt (n : ℝ) * L * M)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = (2 : ℝ) ^ j * (2 * Real.sqrt (n : ℝ) / (L * M)) := by
            have hsne : Real.sqrt (n : ℝ) ≠ 0 := hsn_pos.ne'
            have hLne : L ≠ 0 := hL_pos.ne'
            have hMne : M ≠ 0 := hM_pos.ne'
            field_simp
            exact (Real.sq_sqrt hn_pos.le).symm
          _ ≤ (2 : ℝ) ^ j * (D (StepKind.case2 j) : ℝ) :=
            mul_le_mul_of_nonneg_left hceil (by positivity)
      exact_mod_cast h4
    · have hcnt0 : steps.count (StepKind.case2 j) = 0 := List.count_eq_zero.mpr hmem
      rw [hcnt0, mul_zero]
      exact Nat.zero_le _
  have hD_case3 : ∀ j, 2 * n * steps.count (StepKind.case3 j) ≤ 2 ^ j * D (StepKind.case3 j) := by
    intro j
    by_cases hmem : StepKind.case3 j ∈ steps
    · have hv3 := hval (StepKind.case3 j) hmem
      have hlo3 : (n : ℝ) * L / M ^ 4 < (2 : ℝ) ^ j := hv3.2.1
      have hsq2_pow : ((Real.sqrt 2) ^ j) ^ 2 = (2 : ℝ) ^ j := by
        rw [← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq_ge : Real.sqrt (n : ℝ) * Real.sqrt L / M ^ 2 ≤ (Real.sqrt 2) ^ j := by
        have : (Real.sqrt (n : ℝ) * Real.sqrt L / M ^ 2) ^ 2 ≤ ((Real.sqrt 2) ^ j) ^ 2 := by
          rw [hsq2_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hL_pos.le]
          have : (M ^ 2) ^ 2 = M ^ 4 := by ring
          rw [this]
          exact le_of_lt hlo3
        exact le_of_sq_le_sq this (by positivity)
      have h1 := count_mul_le_sum_map steps (stepGain η n) hgain_nn (StepKind.case3 j)
      dsimp only [stepGain] at h1
      have h2 : (steps.count (StepKind.case3 j) : ℝ) *
          (η * Real.sqrt L / (30000 * M * (Real.sqrt 2) ^ j)) ≤ η := le_trans h1 hsum_eta
      have h3 : (steps.count (StepKind.case3 j) : ℝ) ≤
          30000 * M * (Real.sqrt 2) ^ j / Real.sqrt L := by
        have hpos : 0 < η * Real.sqrt L / (30000 * M * (Real.sqrt 2) ^ j) := by positivity
        have hdiv := (le_div_iff₀ hpos).mpr h2
        have hrew : η / (η * Real.sqrt L / (30000 * M * (Real.sqrt 2) ^ j)) =
            30000 * M * (Real.sqrt 2) ^ j / Real.sqrt L := by
          have hηne : η ≠ 0 := hη0.ne'
          have hsLne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
          have hMne : M ≠ 0 := hM_pos.ne'
          have hs2ne : (Real.sqrt 2) ^ j ≠ 0 := by positivity
          field_simp
        rwa [hrew] at hdiv
      have h4 : (2 : ℝ) * (n : ℝ) * (steps.count (StepKind.case3 j) : ℝ) ≤
          (2 : ℝ) ^ j * (D (StepKind.case3 j) : ℝ) := by
        have hceil : 60000 * M ^ 3 * Real.sqrt (n : ℝ) / L ≤ (D (StepKind.case3 j) : ℝ) :=
          Nat.le_ceil _
        have hstep_alg :
            (2 : ℝ) * (n : ℝ) * (30000 * M * (Real.sqrt 2) ^ j / Real.sqrt L) ≤
              (2 : ℝ) ^ j * (60000 * M ^ 3 * Real.sqrt (n : ℝ) / L) := by
          have hmul : (Real.sqrt (n : ℝ) * Real.sqrt L / M ^ 2) * (Real.sqrt 2) ^ j ≤ (2 : ℝ) ^ j := by
            calc
              (Real.sqrt (n : ℝ) * Real.sqrt L / M ^ 2) * (Real.sqrt 2) ^ j ≤
                  (Real.sqrt 2) ^ j * (Real.sqrt 2) ^ j :=
                mul_le_mul_of_nonneg_right hsq_ge (by positivity)
              _ = ((Real.sqrt 2) ^ j) ^ 2 := (sq _).symm
              _ = (2 : ℝ) ^ j := hsq2_pow
          have hscaled := mul_le_mul_of_nonneg_right hmul
            (by positivity : 0 ≤ 60000 * M ^ 3 * Real.sqrt (n : ℝ) / L)
          have hlhs :
              (Real.sqrt (n : ℝ) * Real.sqrt L / M ^ 2) * (Real.sqrt 2) ^ j *
                (60000 * M ^ 3 * Real.sqrt (n : ℝ) / L) =
              (2 : ℝ) * (n : ℝ) * (30000 * M * (Real.sqrt 2) ^ j / Real.sqrt L) := by
            have hMne : M ≠ 0 := hM_pos.ne'
            have hLne : L ≠ 0 := hL_pos.ne'
            have hsLne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
            field_simp
            rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hL_pos.le]
            ring
          rw [hlhs] at hscaled
          exact hscaled
        calc
          (2 : ℝ) * (n : ℝ) * (steps.count (StepKind.case3 j) : ℝ) ≤
              (2 : ℝ) * (n : ℝ) * (30000 * M * (Real.sqrt 2) ^ j / Real.sqrt L) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
          _ ≤ (2 : ℝ) ^ j * (60000 * M ^ 3 * Real.sqrt (n : ℝ) / L) := hstep_alg
          _ ≤ (2 : ℝ) ^ j * (D (StepKind.case3 j) : ℝ) :=
            mul_le_mul_of_nonneg_left hceil (by positivity)
      exact_mod_cast h4
    · have hcnt0 : steps.count (StepKind.case3 j) = 0 := List.count_eq_zero.mpr hmem
      rw [hcnt0, mul_zero]
      exact Nat.zero_le _
  -- Bound the total degree sum 1 + ∑_{k ∈ steps.toFinset} D k <= rStep * sqrt n
  set S_mid := (Finset.range (J + 1)).filter (fun j =>
    (n : ℝ) * L / M ^ 4 < (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < (n : ℝ) * L ^ 2)
  have hmid_card : (S_mid.card : ℝ) ≤ 4 * M := by
    by_cases hne : S_mid.Nonempty
    · set j₁ := S_mid.min' hne
      set j₂ := S_mid.max' hne
      have hj₁_mem : j₁ ∈ S_mid := Finset.min'_mem S_mid hne
      have hj₂_mem : j₂ ∈ S_mid := Finset.max'_mem S_mid hne
      have hlo1 : (n : ℝ) * L / M ^ 4 < (2 : ℝ) ^ j₁ := (Finset.mem_filter.mp hj₁_mem).2.1
      have hhi2 : (2 : ℝ) ^ j₂ < (n : ℝ) * L ^ 2 := (Finset.mem_filter.mp hj₂_mem).2.2
      have hj12 : j₁ ≤ j₂ := Finset.min'_le S_mid j₂ hj₂_mem
      have hratio : (2 : ℝ) ^ (j₂ - j₁) < L ^ 2 := by
        have h1 : (2 : ℝ) ^ (j₂ - j₁) * (2 : ℝ) ^ j₁ = (2 : ℝ) ^ j₂ := by
          rw [← pow_add, Nat.sub_add_cancel hj12]
        have h2 : (2 : ℝ) ^ (j₂ - j₁) * ((n : ℝ) * L / M ^ 4) < (n : ℝ) * L ^ 2 := by
          calc
            (2 : ℝ) ^ (j₂ - j₁) * ((n : ℝ) * L / M ^ 4) < (2 : ℝ) ^ (j₂ - j₁) * (2 : ℝ) ^ j₁ :=
              mul_lt_mul_of_pos_left hlo1 (by positivity)
            _ = (2 : ℝ) ^ j₂ := h1
            _ < (n : ℝ) * L ^ 2 := hhi2
        have h3 : (2 : ℝ) ^ (j₂ - j₁) < L * M ^ 4 := by
          have hpos : 0 < (n : ℝ) * L / M ^ 4 := by positivity
          have := (lt_div_iff₀ hpos).mpr h2
          have hrew : ((n : ℝ) * L ^ 2) / ((n : ℝ) * L / M ^ 4) = L * M ^ 4 := by
            have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
            have hL0 : L ≠ 0 := hL_pos.ne'
            have hM0 : M ≠ 0 := hM_pos.ne'
            field_simp
          rwa [hrew] at this
        have h4 : L * M ^ 4 ≤ L ^ 2 := by nlinarith only [hg.hM4_le_L, hL_pos]
        linarith only [h3, h4]
      have hlog : ((j₂ - j₁ : ℕ) : ℝ) * Real.log 2 < 2 * M := by
        have := Real.log_lt_log (by positivity) hratio
        rw [Real.log_pow, Real.log_pow] at this
        simpa [M] using this
      have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hdiff : ((j₂ - j₁ : ℕ) : ℝ) ≤ 3 * M := by nlinarith only [hlog, hlog2]
      have hsub : S_mid ⊆ Finset.Icc j₁ j₂ := fun j hj =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le S_mid j hj, Finset.le_max' S_mid j hj⟩
      have hcard_le : S_mid.card ≤ j₂ - j₁ + 1 := by
        have := Finset.card_le_card hsub
        rw [Nat.card_Icc] at this
        omega
      have hcardR : (S_mid.card : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) + 1 := by
        have : (S_mid.card : ℝ) ≤ ((j₂ - j₁ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
        simpa using this
      linarith only [hcardR, hdiff, hg.hM]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hsum_D_le :
      (1 : ℝ) + ∑ k ∈ steps.toFinset, (D k : ℝ) ≤ rStep * Real.sqrt (n : ℝ) := by
    have hcover : steps.toFinset ⊆
        ({StepKind.case1} : Finset StepKind) ∪
          (((Finset.range (J + 1)).image StepKind.case2) ∪ (S_mid.image StepKind.case3)) := by
      intro k hk
      have hk_mem : k ∈ steps := List.mem_toFinset.mp hk
      have hvk := hval k hk_mem
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_range,
        S_mid, Finset.mem_filter]
      cases k with
      | case1 => left; rfl
      | case2 j =>
        right; left
        have hjle : j ≤ J := hvk.1
        exact ⟨j, by omega, rfl⟩
      | case3 j =>
        right; right
        have hjle : j ≤ J := hvk.1
        exact ⟨j, ⟨by omega, hvk.2.1, hvk.2.2⟩, rfl⟩
    have hsplit : ∑ k ∈ steps.toFinset, (D k : ℝ) ≤
        (D StepKind.case1 : ℝ) +
        (∑ k ∈ (Finset.range (J + 1)).image StepKind.case2, (D k : ℝ)) +
        (∑ k ∈ S_mid.image StepKind.case3, (D k : ℝ)) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => (D k : ℝ))
        hcover fun k _ _ => Nat.cast_nonneg (D k)
      have h2 := sum_union_le_of_nonneg
        (s₁ := ({StepKind.case1} : Finset StepKind))
        (s₂ := ((Finset.range (J + 1)).image StepKind.case2) ∪ (S_mid.image StepKind.case3))
        (f := fun k => (D k : ℝ)) (fun k => Nat.cast_nonneg (D k))
      have h3 := sum_union_le_of_nonneg
        (s₁ := (Finset.range (J + 1)).image StepKind.case2)
        (s₂ := S_mid.image StepKind.case3)
        (f := fun k => (D k : ℝ)) (fun k => Nat.cast_nonneg (D k))
      simp only [Finset.sum_singleton] at h2
      linarith only [h1, h2, h3]
    have hD1_le : (D StepKind.case1 : ℝ) ≤ Real.sqrt (n : ℝ) / M :=
      Nat.floor_le (by positivity)
    have hD2_le : ∑ k ∈ (Finset.range (J + 1)).image StepKind.case2, (D k : ℝ) ≤
        6 * Real.sqrt (n : ℝ) / M + 3 * L := by
      have hsum_img : ∑ k ∈ (Finset.range (J + 1)).image StepKind.case2, (D k : ℝ) ≤
          ∑ j ∈ Finset.range (J + 1), (D (StepKind.case2 j) : ℝ) :=
        Finset.sum_image_le_of_nonneg fun j _ => Nat.cast_nonneg _
      have hterm : ∀ j ∈ Finset.range (J + 1),
          (D (StepKind.case2 j) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) / (L * M) + 1 := fun j _ =>
        le_of_lt (Nat.ceil_lt_add_one (by positivity))
      calc
        ∑ k ∈ (Finset.range (J + 1)).image StepKind.case2, (D k : ℝ) ≤
            ∑ j ∈ Finset.range (J + 1), (2 * Real.sqrt (n : ℝ) / (L * M) + 1) :=
          le_trans hsum_img (Finset.sum_le_sum hterm)
        _ = ((J + 1 : ℕ) : ℝ) * (2 * Real.sqrt (n : ℝ) / (L * M) + 1) := by simp; ring
        _ ≤ (3 * L) * (2 * Real.sqrt (n : ℝ) / (L * M) + 1) :=
          mul_le_mul_of_nonneg_right hJ_le (by positivity)
        _ = 6 * Real.sqrt (n : ℝ) / M + 3 * L := by
          have hLne : L ≠ 0 := hL_pos.ne'
          have hMne : M ≠ 0 := hM_pos.ne'
          field_simp; ring
    have hD3_le : ∑ k ∈ S_mid.image StepKind.case3, (D k : ℝ) ≤
        240000 * M ^ 4 * Real.sqrt (n : ℝ) / L + 4 * M := by
      have hsum_img : ∑ k ∈ S_mid.image StepKind.case3, (D k : ℝ) ≤
          ∑ j ∈ S_mid, (D (StepKind.case3 j) : ℝ) :=
        Finset.sum_image_le_of_nonneg fun j _ => Nat.cast_nonneg _
      have hterm : ∀ j ∈ S_mid,
          (D (StepKind.case3 j) : ℝ) ≤ 60000 * M ^ 3 * Real.sqrt (n : ℝ) / L + 1 := fun j _ =>
        le_of_lt (Nat.ceil_lt_add_one (by positivity))
      calc
        ∑ k ∈ S_mid.image StepKind.case3, (D k : ℝ) ≤
            ∑ _j ∈ S_mid, (60000 * M ^ 3 * Real.sqrt (n : ℝ) / L + 1) :=
          le_trans hsum_img (Finset.sum_le_sum hterm)
        _ = (S_mid.card : ℝ) * (60000 * M ^ 3 * Real.sqrt (n : ℝ) / L + 1) := by simp; ring
        _ ≤ (4 * M) * (60000 * M ^ 3 * Real.sqrt (n : ℝ) / L + 1) :=
          mul_le_mul_of_nonneg_right hmid_card (by positivity)
        _ = 240000 * M ^ 4 * Real.sqrt (n : ℝ) / L + 4 * M := by ring
    have hbud : (7 / M + 240000 * M ^ 4 / L + (1 + 3 * L + 4 * M) / Real.sqrt (n : ℝ)) *
        Real.sqrt (n : ℝ) ≤ rStep * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right hg.hdeg_budget hsn_pos.le
    have hbud_eq : (7 / M + 240000 * M ^ 4 / L + (1 + 3 * L + 4 * M) / Real.sqrt (n : ℝ)) *
        Real.sqrt (n : ℝ) =
        1 + Real.sqrt (n : ℝ) / M + (6 * Real.sqrt (n : ℝ) / M + 3 * L) +
          (240000 * M ^ 4 * Real.sqrt (n : ℝ) / L + 4 * M) := by
      have hsne : Real.sqrt (n : ℝ) ≠ 0 := hsn_pos.ne'
      have hMne : M ≠ 0 := hM_pos.ne'
      have hLne : L ≠ 0 := hL_pos.ne'
      field_simp; ring
    linarith only [hsplit, hD1_le, hD2_le, hD3_le, hbud, hbud_eq]
  -- Show nextSet (applySteps F₀ steps) k_last ⊆ graphBall F₀ (rStep * sqrt n)
  have hsub_ball : nextSet (applySteps F₀ steps) k_last ⊆ graphBall F₀ (rStep * Real.sqrt (n : ℝ)) := by
    intro G hG
    set F₁ := applySteps F₀ steps
    have hex_G1 : ∃ G₁ ∈ F₁, ∀ v : Fin n, diffDeg G G₁ v ≤ 1 := by
      by_cases hGF₁ : G ∈ F₁
      · exact ⟨G, hGF₁, fun v => by rw [diffDeg_self]; omega⟩
      · have hpos : 0 < graphPosSens F₁ G := by
          cases k_last with
          | case1 =>
            rcases Finset.mem_union.mp hG with h | h
            · exact absurd h hGF₁
            · exact (Finset.mem_filter.mp h).2
          | case2 j =>
            rcases Finset.mem_union.mp hG with h | h
            · exact absurd h hGF₁
            · have h2j : 0 < 2 ^ j := pow_pos (by norm_num) j
              have := (Finset.mem_filter.mp h).2.1
              omega
          | case3 j =>
            rcases Finset.mem_union.mp hG with h | h
            · exact absurd h hGF₁
            · have h2j : 0 < 2 ^ j := pow_pos (by norm_num) j
              have := (Finset.mem_filter.mp h).2.1
              omega
        rw [graphPosSens_eq, if_neg hGF₁, Finset.card_pos] at hpos
        rcases hpos with ⟨e, he⟩
        exact ⟨flipGraph G e, (Finset.mem_filter.mp he).2, fun v => diffDeg_flipGraph_le_one G e v⟩
    rcases hex_G1 with ⟨G₁, hG₁, hdeg1⟩
    rcases backward_greedy_walk hn_ge1 steps F₀ D (fun _ => ∅)
        (fun k v => by simp [edgeSetDeg])
        (by simpa using hD_case1)
        (fun j => by simpa using hD_case2 j)
        (fun j => by simpa using hD_case3 j)
        G₁ hG₁ with ⟨G₀, hG₀, R', _, hdegR', hdiff⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, G₀, hG₀, fun v => ?_⟩
    have hdiff_sub : ∀ e : Fin (n.choose 2), graphEquiv n G₁ e ≠ graphEquiv n G₀ e →
        e ∈ steps.toFinset.biUnion R' := by
      intro e he
      rcases hdiff e he with ⟨k, hk, heR⟩
      exact Finset.mem_biUnion.mpr ⟨k, List.mem_toFinset.mpr hk, heR⟩
    have hdeg_G1G0 : diffDeg G₁ G₀ v ≤ ∑ k ∈ steps.toFinset, D k := by
      calc
        diffDeg G₁ G₀ v ≤ edgeSetDeg (steps.toFinset.biUnion R') v :=
          diffDeg_le_edgeSetDeg G₁ G₀ (steps.toFinset.biUnion R') hdiff_sub v
        _ ≤ ∑ k ∈ steps.toFinset, edgeSetDeg (R' k) v :=
          edgeSetDeg_biUnion_le steps.toFinset R' v
        _ ≤ ∑ k ∈ steps.toFinset, D k := Finset.sum_le_sum fun k _ => hdegR' k v
    have hdeg_GG0 : diffDeg G G₀ v ≤ 1 + ∑ k ∈ steps.toFinset, D k := by
      have htri := diffDeg_triangle G G₁ G₀ v
      have h1 := hdeg1 v
      omega
    have hdeg_R : (diffDeg G G₀ v : ℝ) ≤ (1 : ℝ) + ∑ k ∈ steps.toFinset, (D k : ℝ) := by
      have : (diffDeg G G₀ v : ℝ) ≤ ((1 + ∑ k ∈ steps.toFinset, D k : ℕ) : ℝ) := by
        exact_mod_cast hdeg_GG0
      simpa using this
    exact le_trans hdeg_R hsum_D_le
  exact le_trans hreach (mu_mono hsub_ball)

private lemma main_expansion {δ ε a : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (ha : 0 < a) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (A : Finset (SimpleGraph (Fin n))),
      IsSymmFamily A →
      δ * (2 : ℝ) ^ (n.choose 2) ≤ (A.card : ℝ) →
      (1 - ε) * (2 : ℝ) ^ (n.choose 2) ≤ (graphBall A (a * Real.sqrt (n : ℝ))).card := by
  set η : ℝ := min (min δ ε) (1 / 4)
  have hη0 : 0 < η := lt_min (lt_min hδ hε) (by norm_num)
  have hη1 : η ≤ 1 / 4 := min_le_right _ _
  have hηδ : η ≤ δ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hηε : η ≤ ε := le_trans (min_le_left _ _) (min_le_right _ _)
  set K : ℕ := Nat.ceil (1 / η)
  have hK_ge1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ 1 / η := (one_le_div hη0).mpr (by linarith only [hη1])
    have : (1 : ℝ) ≤ (K : ℝ) := le_trans h1 (Nat.le_ceil _)
    exact_mod_cast this
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  set rStep : ℝ := a / (K : ℝ)
  have hr_pos : 0 < rStep := by positivity
  rcases exists_goodN hη0 hr_pos with ⟨n₀, hn₀⟩
  refine ⟨n₀, fun n hn A hA_symm hA_card => ?_⟩
  have hg : GoodN η rStep n := hn₀ n hn
  have hA_lo : η ≤ mu A := by
    have hδ_le : δ ≤ mu A := by
      unfold mu
      exact (le_div_iff₀ (by positivity)).mpr hA_card
    exact le_trans hηδ hδ_le
  have hiter : ∀ t : ℕ,
      min (mu A + (t : ℝ) * η) (1 - η) ≤
        mu (graphBall A ((t : ℝ) * rStep * Real.sqrt (n : ℝ))) := by
    intro t
    induction t with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact le_trans (min_le_left _ _) (mu_mono (subset_graphBall_of_nonneg A le_rfl))
    | succ t ih =>
      set B_t := graphBall A ((t : ℝ) * rStep * Real.sqrt (n : ℝ))
      have hB_symm : IsSymmFamily B_t := graphBall_symm hA_symm _
      have hB_lo : η ≤ mu B_t :=
        le_trans hA_lo (mu_mono (subset_graphBall_of_nonneg A (by positivity)))
      have hboost := additive_boost hη0 hη1 hr_pos hg hB_symm hB_lo
      have hsub : graphBall B_t (rStep * Real.sqrt (n : ℝ)) ⊆
          graphBall A (((t + 1 : ℕ) : ℝ) * rStep * Real.sqrt (n : ℝ)) := by
        have hrad : (t : ℝ) * rStep * Real.sqrt (n : ℝ) + rStep * Real.sqrt (n : ℝ) =
            ((t + 1 : ℕ) : ℝ) * rStep * Real.sqrt (n : ℝ) := by
          push_cast; ring
        rw [← hrad]
        exact graphBall_graphBall_subset A _ _
      have hstep : min (mu A + ((t + 1 : ℕ) : ℝ) * η) (1 - η) ≤
          min (mu B_t + η) (1 - η) := by
        refine le_min ?_ (min_le_right _ _)
        by_cases hc : mu A + (t : ℝ) * η ≤ 1 - η
        · have hle : mu A + (t : ℝ) * η ≤ mu B_t := by
            rwa [min_eq_left hc] at ih
          have h1 : min (mu A + ((t + 1 : ℕ) : ℝ) * η) (1 - η) ≤
              mu A + ((t + 1 : ℕ) : ℝ) * η := min_le_left _ _
          push_cast at h1 ⊢
          linarith only [hle, h1]
        · have hle : 1 - η ≤ mu B_t := by
            rwa [min_eq_right (le_of_not_ge hc)] at ih
          have h1 : min (mu A + ((t + 1 : ℕ) : ℝ) * η) (1 - η) ≤ 1 - η :=
            min_le_right _ _
          linarith only [hle, h1, hη0]
      exact le_trans hstep (le_trans hboost (mu_mono hsub))
  have hK_done := hiter K
  have hKη : 1 ≤ (K : ℝ) * η := by
    have := Nat.le_ceil (1 / η)
    exact (div_le_iff₀ hη0).mp this
  have hmu_nn : 0 ≤ mu A := by unfold mu; positivity
  have hmin_eq : min (mu A + (K : ℝ) * η) (1 - η) = 1 - η :=
    min_eq_right (by linarith only [hKη, hmu_nn, hη0])
  rw [hmin_eq] at hK_done
  have hrad_eq : (K : ℝ) * rStep * Real.sqrt (n : ℝ) = a * Real.sqrt (n : ℝ) := by
    rw [mul_div_cancel₀ a hK_pos.ne']
  rw [hrad_eq] at hK_done
  have h1ε : 1 - ε ≤ mu (graphBall A (a * Real.sqrt (n : ℝ))) :=
    le_trans (by linarith only [hηε]) hK_done
  unfold mu at h1ε
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n.choose 2))).mp h1ε

end Green91H4

theorem OMA.solution : OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R3.H4 := by
  intro δ ε a hδ hε ha
  obtain ⟨n₀, hn₀⟩ := Green91H4.main_expansion hδ hε
    (show 0 < a / Real.sqrt 2 by positivity)
  refine ⟨n₀, fun m hm A hA hcard => ?_⟩
  have h := hn₀ (2 * m) (by omega) A hA hcard
  have hr : a / Real.sqrt 2 * Real.sqrt (↑(2 * m) : ℝ) = a * Real.sqrt m := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  rw [hr] at h
  refine h.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro G hG
  obtain ⟨_, G', hG', hv⟩ := Finset.mem_filter.mp hG
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G', hG', hv⟩
