import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R2_H1_R1

-- Credit: @NathanNT
open Finset Real

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R1.lean#L54-L110 (via LTS Wiki)
private theorem popularShift : ∀ N : ℕ, 2 ≤ N → ∀ A U : Finset ℕ, A ⊆ Finset.Icc 1 N → U ⊆ Finset.Icc 1 N →
    ∃ s t : ℕ, ∃ V ⊆ U, (V.card : ℝ) ≤ (1 - (A.card : ℝ)/(2*N)) * U.card ∧
      ∀ x ∈ U, x ∉ V → ∃ y ∈ A, x+s = y+t := by
  classical
  intro N hN A U hA hU
  let P := U ×ˢ A
  let D := Finset.range (2*N)
  let diff (z : ℕ × ℕ) := z.1 + N - z.2
  let fiber (j : ℕ) := P.filter fun z => diff z = j
  have hxy {z : ℕ × ℕ} (hz : z ∈ P) :
      (1 ≤ z.1 ∧ z.1 ≤ N) ∧ 1 ≤ z.2 ∧ z.2 ≤ N :=
    ⟨Finset.mem_Icc.mp (hU (Finset.mem_product.mp hz).1),
     Finset.mem_Icc.mp (hA (Finset.mem_product.mp hz).2)⟩
  have hmap : (P : Set (ℕ × ℕ)).MapsTo diff D := by
    intro z hz
    have hh := hxy hz
    apply Finset.mem_range.mpr
    dsimp [diff]
    omega
  obtain ⟨j,hj,hmax⟩ := D.exists_max_image (fun i => (fiber i).card)
    (show D.Nonempty from ⟨0, Finset.mem_range.mpr (by omega)⟩)
  have hmass : U.card*A.card ≤ (2*N)*(fiber j).card := by
    calc
      U.card*A.card = P.card := (Finset.card_product U A).symm
      _ = ∑ i ∈ D, (fiber i).card := Finset.card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ _i ∈ D, (fiber j).card := Finset.sum_le_sum hmax
      _ = _ := by simp [D]
  let E := (fiber j).image Prod.fst
  have heq {z : ℕ × ℕ} (hz : z ∈ fiber j) : z.1+N = z.2+j := by
    obtain ⟨hzP,hj'⟩ := Finset.mem_filter.mp hz
    have hh := hxy hzP
    change z.1+N-z.2 = j at hj'
    omega
  have hcard : E.card = (fiber j).card := by
    apply Finset.card_image_of_injOn
    intro z hz w hw h
    apply Prod.ext h
    have h1 := heq hz
    have h2 := heq hw
    change z.1 = w.1 at h
    omega
  have hEU : E ⊆ U := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  refine ⟨N,j,U \ E,Finset.sdiff_subset,?_,?_⟩
  · have hNpos : 0 < (2*(N:ℝ)) := by exact_mod_cast (show 0 < 2*N by omega)
    have hm : (U.card:ℝ)*A.card ≤ (2*(N:ℝ))*E.card := by rw [hcard]; exact_mod_cast hmass
    have hfrac : (A.card:ℝ)/(2*N)*U.card ≤ E.card := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
      nlinarith only [hm]
    rw [Finset.card_sdiff_of_subset hEU, Nat.cast_sub (Finset.card_mono hEU)]
    linarith
  · intro x hx hn
    have hxE : x ∈ E := by by_contra h; exact hn (Finset.mem_sdiff.mpr ⟨hx,h⟩)
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hxE
    exact ⟨z.2,(Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2,heq hz⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R1.H2.R2.H2.lean#L7-L39 (via LTS Wiki)
private theorem iterateCover {N : ℕ} (hN : 2 ≤ N)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (m : ℕ) :
    ∃ U ⊆ Finset.Icc 1 N, ∃ s t : ℕ → ℕ,
      (U.card : ℝ) ≤ N * exp (-((A.card : ℝ)/(2*N)) * m) ∧
      ∀ x ∈ Finset.Icc 1 N, x ∉ U → ∃ i < m, ∃ y ∈ A, x+s i = y+t i := by
  let p : ℝ := (A.card : ℝ)/(2*N)
  change ∃ U ⊆ Finset.Icc 1 N, ∃ s t : ℕ → ℕ, (U.card : ℝ) ≤ N * exp (-p * m) ∧ _
  induction m with
  | zero =>
    refine ⟨_, Finset.Subset.rfl, fun _ => 0, fun _ => 0, ?_, ?_⟩
    · simp [Nat.card_Icc]
    · intro x hx hn
      exact (hn hx).elim
  | succ m ih =>
    obtain ⟨U, hU, s, t, hcount, hcovered⟩ := ih
    obtain ⟨u, v, V, hVU, hV, hnew⟩ := popularShift N hN A U hA hU
    refine ⟨V, hVU.trans hU, Function.update s m u, Function.update t m v, ?_, ?_⟩
    · calc
        (V.card : ℝ) ≤ (1-p) * U.card := hV
        _ ≤ exp (-p) * U.card := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [Real.add_one_le_exp (-p)]
        _ ≤ exp (-p) * (N * exp (-p * m)) :=
          mul_le_mul_of_nonneg_left hcount (exp_pos _).le
        _ = N * exp (-p * (m+1 : ℕ)) := by
          rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, exp_add]
          ring
    · intro x hx hxV
      by_cases hxU : x ∈ U
      · obtain ⟨y, hy, hxy⟩ := hnew x hxU hxV
        exact ⟨m, by omega, y, hy, by simpa using hxy⟩
      · obtain ⟨i, hi, y, hy, hxy⟩ := hcovered x hx hxU
        exact ⟨i, by omega, y, hy, by simpa [Function.update_of_ne (Nat.ne_of_lt hi)] using hxy⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R1.H2.R2.H2.lean#L40-L72 (via LTS Wiki)
private theorem translateCover {N : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (ha : 0 < A.card) :
    ∃ q : ℕ, ∃ s t : ℕ → ℕ,
      (q : ℝ)*A.card ≤ 3*N*(1+log N) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ i < q, ∃ y ∈ A, x+s i = y+t i := by
  have hNr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hAr : (0:ℝ) < A.card := by exact_mod_cast ha
  have hAN : (A.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_mono hA).trans_eq (Nat.card_Icc 1 N)
  have hlog : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  let p : ℝ := A.card/(2*(N:ℝ))
  have hp : 0 < p := by dsimp [p]; positivity
  let z : ℝ := (1+log N)/p
  let q := ⌈z⌉₊
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hlo : 1+log N ≤ (q:ℝ)*p := (div_le_iff₀ hp).mp (Nat.le_ceil z)
  have hhi : (q:ℝ) < z+1 := Nat.ceil_lt_add_one hz
  obtain ⟨U, _, s, t, hcnt, hc⟩ := iterateCover hN hA q
  have hlt : (U.card : ℝ) < 1 := by
    calc
      (U.card : ℝ) ≤ N * exp (-p*q) := hcnt
      _ < N * exp (-log N) := by
        apply mul_lt_mul_of_pos_left _ hNr
        apply exp_lt_exp.mpr
        linarith [mul_comm (q:ℝ) p]
      _ = 1 := by rw [exp_neg, exp_log hNr]; exact mul_inv_cancel₀ hNr.ne'
  have hzero : U.card = 0 := by
    have : U.card < 1 := by exact_mod_cast hlt
    omega
  refine ⟨q, s, t, ?_, fun x hx => hc x hx (by simp [Finset.card_eq_zero.mp hzero])⟩
  have heq : z*(A.card:ℝ) = (1+log N)*(2*N) := by dsimp [z,p]; field_simp
  have h := mul_le_mul_of_nonneg_right hhi.le hAr.le
  rw [add_mul, heq, one_mul] at h
  nlinarith [mul_nonneg hNr.le hlog]

-- On the class assigned to a single translate there is no truncation.
private lemma freeOfCovered {k : ℕ} {A : Finset ℕ} {C : Set ℕ} (s t : ℕ)
    (hfree : (A : Set ℕ).IsAPOfLengthFree k)
    (h : ∀ x ∈ C, ∃ y ∈ A, x + s = y + t) : C.IsAPOfLengthFree k := by
  intro T hT hp
  by_cases hk : (k : ℕ∞) ≤ 1
  · exact hk
  obtain ⟨a,d,hcard,heq⟩ := hp
  have ha : a ∈ T := by
    rw [heq]
    exact ⟨0, by simpa using (lt_trans (by decide : (0 : ℕ∞) < 1) (lt_of_not_ge hk)), by simp⟩
  obtain ⟨y, _, hya⟩ := h a (hT ha)
  let f := fun x : ℕ => x + s - t
  have ht (x) (hx : x ∈ T) : t ≤ x + s := by
    obtain ⟨b, _, hb⟩ := h x (hT hx)
    omega
  have hi : Set.InjOn f T := by
    intro x hx z hz h'
    dsimp [f] at h'
    have := ht x hx
    have := ht z hz
    omega
  apply hfree (f '' T)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨b,hb,hb'⟩ := h x (hT hx)
    have : f x = b := by dsimp [f]; omega
    exact this.symm ▸ hb
  · refine ⟨y, d, ?_, ?_⟩
    · rw [← hcard]
      exact hi.encard_image
    · rw [heq]
      ext b
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by dsimp [f]; omega⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a + n • d, ⟨n, hn, rfl⟩, by dsimp [f]; omega⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R2_H1_R1.H1 := by
  intro k N A hN hne hA hfree
  obtain ⟨r,s,t,bound,cover⟩ := translateCover hN hA (card_pos.mpr hne)
  obtain ⟨i₀, hi₀, _⟩ := cover 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have pick (x : ℕ) : ∃ j : Fin r, x ∈ Icc 1 N → ∃ y ∈ A, x + s j = y + t j := by
    by_cases hx : x ∈ Icc 1 N
    · obtain ⟨i,hi,hy⟩ := cover x hx
      exact ⟨⟨i,hi⟩, fun _ => hy⟩
    · exact ⟨⟨i₀,hi₀⟩, fun h => (hx h).elim⟩
  choose c hc using pick
  refine ⟨r,c,?_,?_⟩
  · intro j
    apply freeOfCovered (s j) (t j) hfree
    rintro x ⟨hx,rfl⟩
    exact hc x hx
  · have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
    have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2) hn
    have hconst : 3 * (1 + log N) ≤ 8 * log N := by linarith [Real.log_two_gt_d9]
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : (0:ℝ) < N)]
    exact bound.trans (by nlinarith [mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg (α := ℝ) N)])
