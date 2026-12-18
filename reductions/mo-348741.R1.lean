import OMAStatements.S_mo_348741

/-!
# The signed gap of an Eisenstein prime representation

Write the larger coordinate as b + g. Its norm is g² + 3 b (b + g).
Counting primes in each row g gives two signed moments: the difference of
the counts in residue classes 1 and 2 modulo 3, and the same difference
weighted by g. The latter controls both ratios in Sun's question.

The unsigned first-moment input is Theorem 3 of C. Elsholtz and G. Harman,
"On Conjectures of T. Ordowski and Z.W. Sun Concerning Primes and
Quadratic Forms" (2015), https://doi.org/10.1007/978-3-319-22240-0_4.
The corresponding Lean proof on upstream main is
proofs/OeisA218585.conjecture_3.lean. The uniqueness argument below is
adapted from OMA.SplitPrime.uniqueSecond in the A218585 reduction by
Marcus Buffett, which credits @PanPapag for the split norm representation.
Z.-W. Sun posed the problem at https://mathoverflow.net/questions/348741.
Reduction by @UlteriorAI.
-/

namespace OMA.R_mo_348741_R1

open OMA.S_mo_348741 Finset Filter
open scoped Topology

private theorem row_good {g b N : ℕ} (hg : 0 < g) (hb : 0 < b) :
    Good N (g ^ 2 + 3 * (b * (b + g))) ↔
      (g ^ 2 + 3 * (b * (b + g))).Prime ∧ g ^ 2 + 3 * (b * (b + g)) ≤ N := by
  refine ⟨fun h => ⟨h.1, h.2.2⟩, ?_⟩
  rintro ⟨hp, hN⟩
  refine ⟨hp, ?_, hN⟩
  have hn : 3 < g ^ 2 + 3 * (b * (b + g)) := by
    have := Nat.mul_pos hb (show 0 < b + g by omega)
    have := Nat.pow_pos hg (n := 2)
    omega
  have hnot : ¬ 3 ∣ g ^ 2 + 3 * (b * (b + g)) := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have hg3 : g % 3 = 0 ∨ g % 3 = 1 ∨ g % 3 = 2 := by omega
  have he : (g ^ 2 + 3 * (b * (b + g))) % 3 = (g % 3) ^ 2 % 3 := by
    simp [Nat.add_mod, Nat.pow_mod g 2 3]
  rcases hg3 with h | h | h <;> rw [h] at he <;> norm_num at he <;> omega

/-- Reindex a general weighted norm sum by its positive gap and smaller coordinate. -/
private theorem gap_sum (N : ℕ) (f : ℕ → ℕ → ℤ) :
    sumAB N (fun a b => f (a - b) b) =
      ∑ g ∈ Icc 1 N.sqrt, ∑ b ∈ (Icc 1 N.sqrt).filter (fun b =>
          (g ^ 2 + 3 * (b * (b + g))).Prime ∧ g ^ 2 + 3 * (b * (b + g)) ≤ N), f g b := by
  let s := ((range (N + 1)) ×ˢ (range (N + 1))).filter fun z : ℕ × ℕ =>
    z.2 < z.1 ∧ 0 < z.2 ∧ Good N (z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2)
  let t := ((Icc 1 N.sqrt) ×ˢ (Icc 1 N.sqrt)).filter fun z : ℕ × ℕ =>
    (z.1 ^ 2 + 3 * (z.2 * (z.2 + z.1))).Prime ∧ z.1 ^ 2 + 3 * (z.2 * (z.2 + z.1)) ≤ N
  calc
    _ = ∑ z ∈ s, f (z.1 - z.2) z.2 := by
      rw [Finset.sum_filter, Finset.sum_product]
      rfl
    _ = ∑ z ∈ t, f z.1 z.2 := by
      apply Finset.sum_nbij' (fun z => (z.1 - z.2, z.2)) (fun z => (z.2 + z.1, z.2))
      · rintro ⟨a,b⟩ h
        simp only [s, mem_filter, mem_product, mem_range, t, mem_Icc] at h ⊢
        obtain ⟨_, hab, hb, hp⟩ := h
        have he : (a-b)^2 + 3 * (b * (b + (a-b))) = a^2 + a*b + b^2 := by
          obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab.le
          simp
          ring
        have hq := hp.2.2
        have ha : a ≤ N.sqrt := Nat.le_sqrt.mpr (by nlinarith only [hq, Nat.zero_le (a*b), Nat.zero_le (b^2)])
        exact ⟨⟨⟨by omega, by omega⟩, ⟨hb, by omega⟩⟩, he ▸ hp.1, he ▸ hq⟩
      · rintro ⟨g,b⟩ h
        simp only [s, mem_filter, mem_product, mem_range, t, mem_Icc] at h ⊢
        obtain ⟨⟨⟨hg,_⟩, ⟨hb,_⟩⟩, hpr, hN⟩ := h
        have he : (b+g)^2 + (b+g)*b + b^2 = g^2 + 3*(b*(b+g)) := by ring
        have hp := (row_good hg hb).mpr ⟨hpr,hN⟩
        have hbig : b + g ≤ g ^ 2 + 3 * (b * (b+g)) := by
          have hmul := Nat.mul_le_mul_right (b+g) hb
          nlinarith
        exact ⟨⟨by omega, by omega⟩, by omega, hb, he ▸ hp⟩
      · rintro ⟨a,b⟩ h
        have hab := (mem_filter.mp h).2.1
        change (b + (a-b), b) = (a,b)
        dsimp at hab
        congr 1
        omega
      · rintro ⟨g,b⟩ _
        simp
      · intros
        rfl
    _ = _ := by
      rw [Finset.sum_filter, Finset.sum_product]
      apply sum_congr rfl
      intro g _
      rw [Finset.sum_filter]

private theorem gap_rows (N : ℕ) (w : ℕ → ℤ) :
    sumAB N (fun a b => w (a - b)) =
      ∑ g ∈ Icc 1 N.sqrt, w g *
        (((Icc 1 N.sqrt).filter fun b =>
          (g ^ 2 + 3 * (b * (b + g))).Prime ∧ g ^ 2 + 3 * (b * (b + g)) ≤ N).card : ℤ) := by
  simpa [mul_comm] using gap_sum N (fun g _ => w g)

private theorem gap_residue {a b N : ℕ} (hp : Good N (a^2+a*b+b^2)) :
    ((a : ℤ)-b) % 3 = 1 ∨ ((a : ℤ)-b) % 3 = 2 := by
  have hn : (((a^2+a*b+b^2 : ℕ) : ZMod 3)) = 1 := by
    rw [← ZMod.natCast_mod, hp.2.1]
    rfl
  push_cast at hn
  have hne := (show ∀ u v : ZMod 3, u^2+u*v+v^2=1 → u ≠ v by decide) _ _ hn
  have hd : ¬ (3 : ℤ) ∣ (a : ℤ) - b := by
    intro h
    apply hne
    apply sub_eq_zero.mp
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((a:ℤ)-b) 3).mpr h
  omega

/-- Choose between (a,b) and (b,a) by the nonzero residue of a-b. -/
private theorem oriented_sum (N : ℕ) (f : ℕ → ℕ → ℤ) :
    sumCD N f = sumAB N (fun a b =>
      if ((a : ℤ)-b) % 3 = 1 then f a b else f b a) := by
  let s := range (N+1)
  let v (a b : ℕ) := if 0<a ∧ 0<b ∧ ((a:ℤ)-b)%3=1 ∧ Good N (a^2+a*b+b^2)
    then f a b else 0
  have swap : (∑ a ∈ s, ∑ b ∈ s, if a<b then v a b else 0) =
      ∑ a ∈ s, ∑ b ∈ s, if b<a then v b a else 0 := Finset.sum_comm
  calc
    sumCD N f = ∑ a ∈ s, ∑ b ∈ s,
        ((if b<a then v a b else 0) + (if a<b then v a b else 0)) := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      change v a b = _
      rcases lt_trichotomy a b with h | rfl | h
      · simp [h, h.not_gt]
      · simp [v]
      · simp [h, h.not_gt]
    _ = ∑ a ∈ s, ∑ b ∈ s,
        ((if b<a then v a b else 0) + (if b<a then v b a else 0)) := by
      simp only [sum_add_distrib, swap]
    _ = _ := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      have he : b^2+b*a+a^2 = a^2+a*b+b^2 := by ring
      by_cases hab : b<a
      · by_cases hb : 0<b
        · have ha : 0<a := by omega
          by_cases hp : Good N (a^2+a*b+b^2)
          · rcases gap_residue hp with h | h
            · have hh : ((b:ℤ)-a)%3≠1 := by omega
              simp [v, hab, hb, ha, he, h, hh]
            · have hh : ((b:ℤ)-a)%3=1 := by omega
              simp [v, hab, hb, ha, he, h, hh]
          · simp [v, hab, hb, ha, hp, he]
        · simp [v, hab, hb]
      · simp [hab]

private theorem coordinate_sums (N : ℕ) :
    (sumCD N (fun c _ => c) + sumCD N (fun _ d => d) =
      sumAB N (fun a _ => a) + sumAB N (fun _ b => b)) ∧
    (sumCD N (fun c _ => c) - sumCD N (fun _ d => d) =
      sumAB N (fun a b => (if (a-b)%3=1 then (1:ℤ) else -1) * (a-b : ℕ))) ∧
    sumAB N (fun _ b => b) ≤ sumCD N (fun _ d => d) := by
  simp only [oriented_sum, sumAB]
  constructor
  · simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    split_ifs <;> omega
  constructor
  · simp only [← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases h : b<a ∧ 0<b ∧ Good N (a^2+a*b+b^2)
    · simp only [if_pos h, Int.natCast_sub h.1.le]
      have hm : (((a-b)%3 : ℕ) : ℤ) = ((a:ℤ)-b)%3 := by
        rw [Int.natCast_mod, Int.natCast_sub h.1.le]
        norm_num
      split_ifs <;> omega
    · simp [h]
  · apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro b _
    split_ifs <;> omega

private theorem smaller_pos {N : ℕ} (hN : 7 ≤ N) : 0 < sumAB N (fun _ b => b) := by
  unfold sumAB
  apply sum_pos'
  · intro a _
    apply sum_nonneg
    intro b _
    split <;> positivity
  · refine ⟨2, mem_range.mpr (by omega), ?_⟩
    apply sum_pos'
    · intro b _
      split <;> positivity
    · refine ⟨1, mem_range.mpr (by omega), ?_⟩
      norm_num [Good, hN]

private theorem sign_rows (N : ℕ) :
    (sumAB N fun a b => jacobiSym ((a:ℤ)-b) 3) =
      sumAB N (fun a b => if (a-b)%3=1 then (1:ℤ) else -1) := by
  unfold sumAB
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases h : b<a ∧ 0<b ∧ Good N (a^2+a*b+b^2)
  · simp only [if_pos h]
    have hm : (((a-b)%3 : ℕ) : ℤ) = ((a:ℤ)-b)%3 := by
      rw [Int.natCast_mod, Int.natCast_sub h.1.le]
      norm_num
    rw [jacobiSym.mod_left]
    rcases gap_residue h.2.2 with hr | hr
    · have he : (a-b)%3 = 1 := by omega
      norm_num [he, hr]
    · have he : (a-b)%3 ≠ 1 := by omega
      norm_num [he, hr]
  · simp [h]

private lemma uniqueSecond (p : ℕ) (hp : p.Prime) (a b c d : ℕ)
    (hb : 0 < b) (hab : b < a) (hd : 0 < d) (hcd : d < c)
    (h₁ : a ^ 2 + a * b + b ^ 2 = p) (h₂ : c ^ 2 + c * d + d ^ 2 = p) : b = d := by
  let : Fact p.Prime := ⟨hp⟩
  have h₁' : (a : ZMod p) ^ 2 + a * b + b ^ 2 = 0 := by
    simpa using congrArg (fun n : ℕ => (n : ZMod p)) h₁
  have h₂' : (c : ZMod p) ^ 2 + c * d + d ^ 2 = 0 := by
    simpa using congrArg (fun n : ℕ => (n : ZMod p)) h₂
  have hf : ((a : ZMod p) * d - b * c) * (a * c - b * d) = 0 := by
    linear_combination (c : ZMod p) * d * h₁' - (a : ZMod p) * b * h₂'
  have hac : a * c < p := by
    rcases le_total a c with h | h
    · have hsq := Nat.mul_le_mul_right c h
      nlinarith [Nat.mul_pos (hd.trans hcd) hd]
    · have hsq := Nat.mul_le_mul_left a h
      nlinarith [Nat.mul_pos (hb.trans hab) hb]
  have hbc := Nat.mul_lt_mul_of_pos_right hab (by omega : 0 < c)
  have had := Nat.mul_lt_mul_of_pos_left hcd (by omega : 0 < a)
  have hbd := Nat.mul_lt_mul_of_pos_right hab hd
  have liftEq (u v : ℕ) (hu : u < p) (hv : v < p) (h : (u : ZMod p) = v) : u = v := by
    simpa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using
      (ZMod.natCast_eq_natCast_iff' u v p).mp h
  have hcross : a * d = b * c := by
    rcases mul_eq_zero.mp hf with h | h
    · exact liftEq _ _ (had.trans hac) (hbc.trans hac) (by simpa using sub_eq_zero.mp h)
    · have he := liftEq (a*c) (b*d) hac (hbd.trans (had.trans hac)) (by simpa using sub_eq_zero.mp h)
      omega
  have he : p * d ^ 2 = p * b ^ 2 := calc
    p * d ^ 2 = (a*d) ^ 2 + (a*d)*(b*d) + (b*d) ^ 2 := by rw [← h₁]; ring
    _ = p * b ^ 2 := by rw [hcross, ← h₂]; ring
  have := Nat.eq_of_mul_eq_mul_left hp.pos he
  nlinarith

/-- Transfer any coordinate statistic from the finite square in the problem
statement to the usual prime-indexed sum used in the first-moment theorem. -/
private theorem sumAB_primes (N : ℕ) (x y : ℕ → ℕ)
    (hxy : ∀ p, p.Prime → p%3=1 →
      0 < y p ∧ y p < x p ∧ x p ^ 2 + x p * y p + y p ^ 2 = p)
    (f : ℕ → ℕ → ℤ) :
    sumAB N f = ∑ p ∈ (range (N+1)).filter (fun p => p.Prime ∧ p%3=1), f (x p) (y p) := by
  let s := ((range (N+1)) ×ˢ (range (N+1))).filter fun z : ℕ × ℕ =>
    z.2 < z.1 ∧ 0 < z.2 ∧ Good N (z.1^2+z.1*z.2+z.2^2)
  calc
    _ = ∑ z ∈ s, f z.1 z.2 := by
      rw [Finset.sum_filter, Finset.sum_product]
      rfl
    _ = _ := by
      let norm (z : ℕ × ℕ) := z.1^2+z.1*z.2+z.2^2
      have inverse (z : ℕ × ℕ) (hz : z ∈ s) : (x (norm z), y (norm z)) = z := by
        rcases z with ⟨a,b⟩
        obtain ⟨hab,hb,hp⟩ := (mem_filter.mp hz).2
        let p := norm (a,b)
        obtain ⟨hy,hlt,hn⟩ := hxy p hp.1 hp.2.1
        have hyb : y p = b := uniqueSecond p hp.1 _ _ _ _ hy hlt hb hab hn rfl
        have hxa : x p = a := by
          rw [hyb] at hn
          change x p ^ 2 + x p * b + b ^ 2 = a ^ 2 + a * b + b ^ 2 at hn
          rcases lt_trichotomy (x p) a with h | h | h
          · nlinarith only [hn, Nat.mul_self_lt_mul_self h, Nat.mul_le_mul_right b h.le]
          · exact h
          · nlinarith only [hn, Nat.mul_self_lt_mul_self h, Nat.mul_le_mul_right b h.le]
        exact Prod.ext hxa hyb
      apply Finset.sum_nbij' norm (fun p => (x p, y p))
      · intro z hz
        have h := (mem_filter.mp hz).2.2.2
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.2.2), h.1, h.2.1⟩
      · intro p hp
        obtain ⟨hm,hpr,hmod⟩ := mem_filter.mp hp
        obtain ⟨hy,hlt,hn⟩ := hxy p hpr hmod
        have hx : x p ≤ p := by
          nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (x p)]
        simp only [s, mem_filter, mem_product, mem_range] at *
        refine ⟨⟨by omega, by omega⟩, hlt, hy, ?_⟩
        rw [hn]
        exact ⟨hpr, hmod, by omega⟩
      · exact inverse
      · intro p hp
        exact (hxy p (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2).2.2
      · intro z hz
        exact (congrArg (fun q : ℕ × ℕ => f q.1 q.2) (inverse z hz)).symm

/-- Bias between the two nonzero classes of the positive gap. -/
def H1 : Prop :=
  ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N →
    let row (g : ℕ) := (Icc 1 N.sqrt).filter fun b =>
      (g ^ 2 + 3 * (b * (b + g))).Prime ∧ g ^ 2 + 3 * (b * (b + g)) ≤ N
    |((∑ g ∈ Icc 1 N.sqrt, (if g % 3 = 1 then (1 : ℤ) else -1) * (row g).card : ℤ) : ℝ)| ≤
      K * Real.sqrt N

/-- The first moment of the same signed rows, relative to the sum of the smaller coordinate. -/
def H2 : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 7 ≤ N →
    let row (g : ℕ) := (Icc 1 N.sqrt).filter fun b =>
      (g ^ 2 + 3 * (b * (b + g))).Prime ∧ g ^ 2 + 3 * (b * (b + g)) ≤ N
    |((∑ g ∈ Icc 1 N.sqrt, ((if g % 3 = 1 then (1 : ℤ) else -1) * g) * (row g).card : ℤ) : ℝ)| *
      Real.sqrt N ≤ K * ((∑ g ∈ Icc 1 N.sqrt, ∑ b ∈ row g, (b : ℤ) : ℤ) : ℝ)

/-- The unsigned ordered-coordinate limit, with the usual strict prime cutoff. -/
def H3 : Prop :=
  ∃ x y : ℕ → ℕ,
    (∀ p, p.Prime → p % 3 = 1 →
      0 < y p ∧ y p < x p ∧ x p ^ 2 + x p * y p + y p ^ 2 = p) ∧
    Tendsto (fun n : ℕ =>
      (∑ p ∈ (range n).filter (fun p => p.Prime ∧ p%3=1), (x p : ℝ)) /
      (∑ p ∈ (range n).filter (fun p => p.Prime ∧ p%3=1), (y p : ℝ)))
      atTop (𝓝 (1 + Real.sqrt 3))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_348741.main := by
  rintro ⟨K₀,h₀⟩ ⟨K,hK,h₁⟩ ⟨x,y,hxy,hlimit⟩
  refine ⟨⟨K₀, ?_⟩, ?_⟩
  · intro N hN
    rw [sign_rows, gap_rows N (fun g => if g%3=1 then (1:ℤ) else -1)]
    exact h₀ N hN
  let A (N : ℕ) : ℝ := sumAB N (fun a _ => a)
  let B (N : ℕ) : ℝ := sumAB N (fun _ b => b)
  let C (N : ℕ) : ℝ := sumCD N (fun c _ => c)
  let D (N : ℕ) : ℝ := sumCD N (fun _ d => d)
  have horder (N : ℕ) : B N ≤ D N := by
    dsimp only [B,D]
    exact_mod_cast (coordinate_sums N).2.2
  have hpos (N : ℕ) (hN : 7 ≤ N) : 0 < B N := by
    dsimp only [B]
    exact_mod_cast smaller_pos hN
  have htotal (N : ℕ) : C N + D N = A N + B N := by
    dsimp only [A,B,C,D]
    exact_mod_cast (coordinate_sums N).1
  have hbound (N : ℕ) (hN : 7 ≤ N) : |C N - D N| * Real.sqrt N ≤ K * B N := by
    have he := (coordinate_sums N).2.1
    rw [gap_rows N (fun g => (if g%3=1 then (1:ℤ) else -1) * (g : ℤ))] at he
    change |(_ : ℝ) - (_ : ℝ)| * _ ≤ _
    dsimp only [B,C,D]
    rw [← Int.cast_sub, he, gap_sum N (fun _ b => (b : ℤ))]
    exact h₁ N hN
  constructor
  · refine ⟨K, ?_⟩
    intro N hN
    have hD := (hpos N hN).trans_le (horder N)
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<N by omega))
    change |C N / D N - 1| ≤ K / Real.sqrt N
    rw [div_sub_one hD.ne', abs_div, abs_of_pos hD, div_le_div_iff₀ hD hs]
    exact (hbound N hN).trans (mul_le_mul_of_nonneg_left (horder N) hK)
  · have hratio : Tendsto (fun N => A N / B N) atTop (𝓝 (1 + Real.sqrt 3)) := by
      have h := hlimit.comp (tendsto_add_atTop_nat 1)
      change Tendsto (fun N : ℕ =>
        (∑ p ∈ (range (N+1)).filter (fun p => p.Prime ∧ p%3=1), (x p : ℝ)) /
        (∑ p ∈ (range (N+1)).filter (fun p => p.Prime ∧ p%3=1), (y p : ℝ))) _ _ at h
      simpa only [A, B, sumAB_primes _ x y hxy, Int.cast_sum, Int.cast_natCast] using h
    have hzero : Tendsto (fun N => (C N - D N) / B N) atTop (𝓝 0) := by
      apply squeeze_zero_norm' (a := fun N : ℕ => K / Real.sqrt N)
      · filter_upwards [eventually_ge_atTop 7] with N hN
        have hb := hpos N hN
        have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<N by omega))
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hb, div_le_div_iff₀ hb hs]
        exact hbound N hN
      · exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop K
    have hl := ((hratio.add (tendsto_const_nhds (x := (1 : ℝ)))).add hzero).div_const 2
    have ht : (1 + Real.sqrt 3 + 1 + 0) / 2 = 1 + Real.sqrt 3 / 2 := by ring
    rw [ht] at hl
    apply hl.congr'
    filter_upwards [eventually_ge_atTop 7] with N hN
    have hb := (hpos N hN).ne'
    change (A N / B N + 1 + (C N - D N) / B N) / 2 = C N / B N
    field_simp [hb]
    linarith [htotal N]

end OMA.R_mo_348741_R1
