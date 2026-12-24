import OMAStatements.S_arxiv_2101_03537

-- Reduction arxiv-2101.03537.R2 of Pure pairs. VII. Homogeneous submatrices in 0/1-matrices with a forbidden submatrix
-- Credit: @bravehon8690
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2101_03537_R2
open Finset OMA.S_arxiv_2101_03537

/-- One-sided degree cleanup. Delete at most half the columns, using
the sum of column degrees to bound the number of heavy columns. -/
def H1 : Prop := ∀ (m n K : ℕ) (G : Bigraph m n)
    (S : Finset (Fin m)) (T : Finset (Fin n)), 2 ≤ K →
    (∀ i ∈ S, (2*K) * (T.filter fun j => G i j = true).card < T.card) →
    ∃ V : Finset (Fin n), V ⊆ T ∧ T.card ≤ 2*V.card ∧
      (∀ i ∈ S, K * (V.filter fun j => G i j = true).card ≤ V.card) ∧
      (∀ j ∈ V, K * (S.filter fun i => G i j = true).card ≤ S.card)

/-- Sparse embedding problem. Only H is excluded. Both maximum degrees
are small on the given rectangle, and only an all-zero pair is sought. -/
def H2 : Prop := ∀ (a b : ℕ) (H : Bigraph a b), (underlyingGraph H).IsAcyclic →
    ∃ K L : ℕ, 2 ≤ K ∧ 0 < L ∧
      ∀ (m n t : ℕ) (G : Bigraph m n) (S : Finset (Fin m)) (T : Finset (Fin n)),
        0 < t → L*t ≤ S.card → L*t ≤ T.card → ¬ Contains G H →
        (∀ i ∈ S, K * (T.filter fun j => G i j = true).card ≤ T.card) →
        (∀ j ∈ T, K * (S.filter fun i => G i j = true).card ≤ S.card) →
        ∃ (U : Finset (Fin m)) (V : Finset (Fin n)),
          t ≤ U.card ∧ t ≤ V.card ∧ ∀ i ∈ U, ∀ j ∈ V, G i j = false

lemma blocks (a m w : ℕ) (h : a*w ≤ m) :
    ∃ R : Fin a → Finset (Fin m), (∀ i, (R i).card = w) ∧
      ∀ i j, i < j → ∀ x ∈ R i, ∀ y ∈ R j, x < y := by
  let f (i : Fin a) (k : Fin w) : Fin m :=
    ⟨i.val*w+k.val, by
      have := Nat.mul_le_mul_right w i.isLt
      rw [Nat.succ_mul] at this
      omega⟩
  refine ⟨fun i => univ.image (f i), fun i => ?_, ?_⟩
  · have hf : Function.Injective (f i) := by
      intro k l he
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  · intro i j hij x hx y hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hy
    have hh := Nat.mul_le_mul_right w (show i.val+1 ≤ j.val from hij)
    rw [Nat.succ_mul] at hh
    change i.val*w+k.val < j.val*w+l.val
    omega

lemma dense_rows {b m n K t : ℕ} (G : Bigraph m n) (ht : 0 < t) (hk : 1 ≤ K)
    (dense : ∀ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
      t ≤ S.card → t ≤ T.card →
      ∃ i ∈ S, T.card ≤ K * (T.filter fun j => G i j = c).card)
    (a : ℕ) (H : Bigraph a b) (R : Fin a → Finset (Fin m))
    (C : Fin b → Finset (Fin n))
    (hr : ∀ i, b*t < (R i).card) (hc : ∀ j, K^a*t ≤ (C j).card) :
    ∃ (f : Fin a → Fin m) (g : Fin b → Fin n),
      (∀ i, f i ∈ R i) ∧ (∀ j, g j ∈ C j) ∧ ∀ i j, G (f i) (g j) = H i j := by
  classical
  induction a generalizing C with
  | zero =>
    have hh : ∀ j, (C j).Nonempty := by
      intro j
      apply card_pos.mp
      simpa using lt_of_lt_of_le (by simpa using ht : 0 < K^0*t) (hc j)
    choose g hg using hh
    exact ⟨Fin.elim0,g,fun i => Fin.elim0 i,hg,fun i => Fin.elim0 i⟩
  | succ a ih =>
    let B (j : Fin b) := (R 0).filter fun i =>
      K * ((C j).filter fun l => G i l = H 0 j).card < (C j).card
    have hct (j : Fin b) : t ≤ (C j).card :=
      le_trans (Nat.le_mul_of_pos_left t (by positivity)) (hc j)
    have hb (j : Fin b) : (B j).card ≤ t := by
      by_contra! he
      obtain ⟨i,hi,hi'⟩ := dense (B j) (C j) (H 0 j) he.le (hct j)
      exact (not_lt_of_ge hi') (mem_filter.mp hi).2
    have hu : (univ.biUnion B).card ≤ b*t := by
      calc
        _ ≤ ∑ j : Fin b, (B j).card := card_biUnion_le
        _ ≤ ∑ _j : Fin b, t := sum_le_sum fun j _ => hb j
        _ = _ := by simp
    obtain ⟨x,hx,hout⟩ := exists_mem_notMem_of_card_lt_card (hu.trans_lt (hr 0))
    let D (j : Fin b) := (C j).filter fun l => G x l = H 0 j
    have hd (j : Fin b) : K^a*t ≤ (D j).card := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < K)
      rw [← mul_assoc, ← pow_succ']
      apply (hc j).trans
      by_contra! hh
      exact hout (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hx,hh⟩⟩)
    obtain ⟨f,g,hf,hg,he⟩ := ih (fun i => H i.succ) (fun i => R i.succ) D
      (fun i => hr i.succ) hd
    refine ⟨Fin.cons x f,g,?_,fun j => (mem_filter.mp (hg j)).1,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hx
      | succ k => simpa using hf k
    · intro i j
      cases i using Fin.cases with
      | zero => simpa using (mem_filter.mp (hg j)).2
      | succ k => simpa using he k j
lemma extract {a b m n : ℕ} (G : Bigraph m n) (H : Bigraph a b)
    (avoid : ¬ Contains G H) (K t : ℕ) (ht : 0 < t) (hk : 1 ≤ K)
    (hm : a*((b+1)*t) ≤ m) (hn : b*(K^a*t) ≤ n) :
    ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
      t ≤ S.card ∧ t ≤ T.card ∧ ∀ i ∈ S,
        K * (T.filter fun j => G i j = c).card < T.card := by
  classical
  by_contra! bad
  obtain ⟨R,hR,hR'⟩ := blocks _ _ _ hm
  obtain ⟨C,hC,hC'⟩ := blocks _ _ _ hn
  obtain ⟨f,g,hf,hg,he⟩ := dense_rows G ht hk bad a H R C
    (fun i => by rw [hR, add_mul, one_mul]; omega) (fun j => (hC j).ge)
  exact avoid ⟨f,g,fun i j h => hR' i j h _ (hf i) _ (hf j),
    fun i j h => hC' i j h _ (hg i) _ (hg j),he⟩

lemma lift_zero {a b m n K L t : ℕ} (H : Bigraph a b)
    (hclean : H1) (hK : 2 ≤ K) (ht : 0 < t)
    (sparse : ∀ (m n t : ℕ) (G : Bigraph m n) (S : Finset (Fin m)) (T : Finset (Fin n)),
        0 < t → L*t ≤ S.card → L*t ≤ T.card → ¬ Contains G H →
        (∀ i ∈ S, K * (T.filter fun j => G i j = true).card ≤ T.card) →
        (∀ j ∈ T, K * (S.filter fun i => G i j = true).card ≤ S.card) →
        ∃ (U : Finset (Fin m)) (V : Finset (Fin n)),
          t ≤ U.card ∧ t ≤ V.card ∧ ∀ i ∈ U, ∀ j ∈ V, G i j = false)
    (G : Bigraph m n) (S : Finset (Fin m)) (T : Finset (Fin n)) (ha : ¬ Contains G H)
    (hs : 2*L*t ≤ S.card) (ht' : 2*L*t ≤ T.card)
    (hd : ∀ i ∈ S, (2*K) * (T.filter fun j => G i j = true).card < T.card) :
    ∃ (U : Finset (Fin m)) (V : Finset (Fin n)),
          t ≤ U.card ∧ t ≤ V.card ∧ ∀ i ∈ U, ∀ j ∈ V, G i j = false := by
  obtain ⟨V,_,hv,hrow,hcol⟩ := hclean m n K G S T hK hd
  rw [mul_assoc] at hs ht'
  exact sparse m n t G S V ht (by omega) (by omega) ha hrow hcol

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2101_03537.main := by
  intro hclean hsparse a b H hacy
  obtain ⟨K,L,hK,hL,hsp⟩ := hsparse a b H hacy
  let D := a*(b+1)*(2*L) + b*(2*K)^a*(2*L) + 1
  have hD : 0 < D := Nat.succ_pos _
  refine ⟨1 / (2 * (D:ℝ)), by positivity, ?_⟩
  intro m n N G hm hn ha hb
  have scale : ∀ t : ℕ, N ≤ 2*D*t → 1/(2*(D:ℝ)) * (N:ℝ) ≤ (t:ℝ) := by
    intro t h
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast h
  by_cases h0 : N = 0
  · subst N
    exact ⟨∅,∅,false,by simp,by simp,by simp⟩
  by_cases small : N < D
  · let x : Fin m := ⟨0,by omega⟩
    let y : Fin n := ⟨0,by omega⟩
    exact ⟨{x},{y},G x y,scale _ (by simp; omega),scale _ (by simp; omega),by simp⟩
  let t := N / D
  have ht : 0 < t := Nat.div_pos (by omega) hD
  have hdt : D*t ≤ N := Nat.mul_div_le N D
  have ht' : N ≤ 2*D*t := by
    have h1 := Nat.mod_add_div N D
    have h2 := Nat.mod_lt N hD
    have h3 := Nat.le_mul_of_pos_right D ht
    rw [mul_assoc]
    unfold t at *
    omega
  have hrow : a*((b+1)*(2*L*t)) ≤ m := by
    rw [← mul_assoc, ← mul_assoc]
    exact (Nat.mul_le_mul_right t (by unfold D; omega :
      a*(b+1)*(2*L) ≤ D)).trans (hdt.trans hm)
  have hcol : b*((2*K)^a*(2*L*t)) ≤ n := by
    rw [← mul_assoc, ← mul_assoc]
    exact (Nat.mul_le_mul_right t (by unfold D; omega :
      b*(2*K)^a*(2*L) ≤ D)).trans (hdt.trans hn)
  obtain ⟨S,T,c,hs,htc,hd⟩ := extract G H ha (2*K) (2*L*t)
    (by positivity) (by omega) hrow hcol
  cases c with
  | true =>
    obtain ⟨U,V,hu,hv,he⟩ := lift_zero H hclean hK ht hsp G S T ha hs htc hd
    exact ⟨U,V,false,scale _ (ht'.trans (Nat.mul_le_mul_left _ hu)),
      scale _ (ht'.trans (Nat.mul_le_mul_left _ hv)),he⟩
  | false =>
    have hc : ¬ Contains (bicomplement G) H := by
      rintro ⟨f,g,hf,hg,he⟩
      apply hb
      refine ⟨f,g,hf,hg,fun i j => ?_⟩
      simpa [bicomplement] using congrArg Bool.not (he i j)
    obtain ⟨U,V,hu,hv,he⟩ := lift_zero H hclean hK ht hsp (bicomplement G) S T
      hc hs htc (by simpa [bicomplement] using hd)
    exact ⟨U,V,true,scale _ (ht'.trans (Nat.mul_le_mul_left _ hu)),
      scale _ (ht'.trans (Nat.mul_le_mul_left _ hv)),
      fun i hi j hj => by simpa [bicomplement] using he i hi j hj⟩

end OMA.R_arxiv_2101_03537_R2
