import FormalConjectures.ErdosProblems.«554»

section
open SimpleGraph Finset
open scoped Classical

variable {V W : Type*} [Fintype V]

private lemma gp (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (L : ℕ) (hdeg : ∀ w ∈ W, L ≤ #(W.filter (G.Adj w))) (w₀ : V) (hw₀ : w₀ ∈ W) :
    ∀ m, m ≤ L → ∃ u w : V, ∃ p : G.Walk u w, p.IsPath ∧ p.length = m ∧ ∀ x ∈ p.support, x ∈ W
  | 0, _ => ⟨w₀, w₀, .nil, .nil, rfl, by simp [hw₀]⟩
  | m + 1, hm => by
    obtain ⟨u, w, p, hp, hlen, hsup⟩ := gp G W L hdeg w₀ hw₀ m (by omega)
    obtain ⟨x, hx, hxp⟩ : ∃ x ∈ W.filter (G.Adj u), x ∉ p.support := by
      by_contra! hcon
      have h1 := card_le_card (show W.filter (G.Adj u) ⊆ p.support.toFinset.erase u from fun x hx => mem_erase.2 ⟨fun h => G.irrefl (h ▸ (mem_filter.1 hx).2), List.mem_toFinset.2 (hcon x hx)⟩)
      have h2 := List.toFinset_card_le p.support
      rw [card_erase_of_mem (by simp)] at h1; rw [Walk.length_support] at h2; have := hdeg u (hsup u p.start_mem_support); omega
    have hadj : G.Adj x u := (mem_filter.1 hx).2.symm
    refine ⟨x, w, .cons hadj p, (Walk.cons_isPath_iff hadj p).2 ⟨hp, hxp⟩, by simp [hlen], fun y hy => ?_⟩
    rcases List.mem_cons.1 (Walk.support_cons _ _ ▸ hy) with rfl | hy; exact (mem_filter.1 hx).1; exact hsup y hy

private def dg (P : W → W → Prop) [DecidableRel P] (X : Finset W) (x : W) : ℕ := #(X.filter (P x))
private def oc (P : W → W → Prop) [DecidableRel P] (X : Finset W) : ℕ := ∑ x ∈ X, dg P X x

private lemma olo (P Q R : W → W → Prop) [DecidableRel P] [DecidableRel Q] [DecidableRel R] (h : ∀ x y, R x y → P x y ∨ Q x y) (X : Finset W) : oc R X ≤ oc P X + oc Q X := by
  unfold oc; rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => (card_le_card fun y hy => ?_).trans (card_union_le _ _)
  obtain ⟨hyX, hR⟩ := mem_filter.1 hy
  exact (h x y hR).elim (fun h1 => mem_union_left _ (mem_filter.2 ⟨hyX, h1⟩)) (fun h1 => mem_union_right _ (mem_filter.2 ⟨hyX, h1⟩))

private lemma sol (P : W → W → Prop) [DecidableRel P] (hsymm : ∀ x y, P x y → P y x) (S : Finset W) (q : ℕ) (hlow : ∀ X ⊆ S, X.Nonempty → ∃ x ∈ X, dg P X x ≤ q) :
    ∀ X ⊆ S, oc P X ≤ 2 * q * #X := fun X => by
  induction X using Finset.strongInduction with | H X ih =>
    intro hXS; rcases X.eq_empty_or_nonempty with rfl | hne
    · simp [oc]
    obtain ⟨x, hx, hdx⟩ := hlow X hXS hne
    have her : oc P X ≤ oc P (X.erase x) + 2 * dg P X x := by
      unfold oc; rw [← add_sum_erase X _ hx]
      have h1 y (_ : y ∈ X.erase x) : dg P X y ≤ dg P (X.erase x) y + (if P y x then 1 else 0) :=
        (card_le_card (t := (X.erase x).filter (P y) ∪ ({x} : Finset W).filter (P y)) fun z hz => by
          obtain ⟨hzX, hP⟩ := mem_filter.1 hz
          exact if hzx : z = x then mem_union_right _ (mem_filter.2 ⟨mem_singleton.2 hzx, hP⟩) else mem_union_left _ (mem_filter.2 ⟨mem_erase.2 ⟨hzx, hzX⟩, hP⟩)).trans
          ((card_union_le _ _).trans_eq (by rw [filter_singleton]; split_ifs <;> simp [dg]))
      have h2 : ∑ y ∈ X.erase x, (if P y x then 1 else 0) ≤ dg P X x := by
        rw [← card_filter]; exact card_le_card fun y hy => mem_filter.2 ⟨(mem_erase.1 (mem_filter.1 hy).1).2, hsymm _ _ (mem_filter.1 hy).2⟩
      have h3 := sum_le_sum h1; rw [sum_add_distrib] at h3; omega
    have h2 := ih (X.erase x) (erase_ssubset hx) ((erase_subset _ _).trans hXS); have h3 := card_erase_add_one hx; nlinarith

private def bnd (q : ℕ) : ℕ → ℕ → ℕ
  | s, 0 => 2 * s + 1
  | s, k + 1 => 1 + 2 * s + (k + 1) * bnd q (s + q) k

private lemma mc (n : ℕ) (hn : 1 ≤ n) {K : ℕ} (C : TopEdgeLabeling V (Fin K)) (hfree : ∀ c, ¬ cycleGraph (2 * n + 1) ⊑ C.labelGraph c) :
    ∀ k (A : Finset (Fin K)), #A = k → ∀ s (U : Finset V), (∀ X ⊆ U, oc (fun x y => x ≠ y ∧ ∀ c ∈ A, ¬ (C.labelGraph c).Adj x y) X ≤ 2 * s * #X) → #U ≤ bnd (2 * n - 2) s k
  | 0, A, hA, s, U, hU => by
    obtain rfl : A = ∅ := card_eq_zero.1 hA; have h := hU U le_rfl
    have hoc : oc (fun x y => x ≠ y ∧ ∀ c ∈ (∅ : Finset (Fin K)), ¬ (C.labelGraph c).Adj x y) U = #U * (#U - 1) := by
      unfold oc dg; rw [sum_congr rfl (g := fun _ => #U - 1) fun x hx => by simp [filter_ne, card_erase_of_mem hx]]; simp
    rw [hoc] at h; simp only [bnd]
    rcases Nat.eq_zero_or_pos #U with h0 | h0
    · omega
    · by_contra hc
      have : 2 * s + 1 ≤ #U - 1 := by omega
      nlinarith
  | k + 1, A, hA, s, U, hU => by
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    let G c := C.labelGraph c
    obtain ⟨v, hvU, hv⟩ : ∃ x ∈ U, dg (fun x y => x ≠ y ∧ ∀ c ∈ A, ¬ (G c).Adj x y) U x ≤ 2 * s :=
      exists_le_of_sum_le hne (by have h := hU U le_rfl; unfold oc at h; rw [sum_const, smul_eq_mul]; linarith)
    have hS c (hc : c ∈ A) : #(U.filter ((G c).Adj v)) ≤ bnd (2 * n - 2) (s + (2 * n - 2)) k := by
      set S := U.filter ((G c).Adj v)
      have hlow X (hXS : X ⊆ S) : X.Nonempty → ∃ x ∈ X, dg (G c).Adj X x ≤ 2 * n - 2 := fun ⟨w₀, hw₀⟩ => by
        by_contra! hcon
        obtain ⟨u, w, p, hp, hlen, hsup⟩ := gp (G c) X (2 * n - 1) (fun w hw => by have := hcon w hw; unfold dg at this; omega) w₀ hw₀ (2 * n - 1) le_rfl
        have hvS y (hy : y ∈ X) : (G c).Adj v y := (mem_filter.1 (hXS hy)).2
        have hv' : v ∉ p.support := fun hvp => (G c).irrefl (hvS v (hsup v hvp))
        refine hfree c ((cycleGraph_isContained_iff (by omega)).2 ⟨v, .cons (hvS u (hsup u p.start_mem_support)) (p.concat (hvS w (hsup w p.end_mem_support)).symm), ?_, by simp [Walk.length_concat, hlen]; omega⟩)
        rw [Walk.cons_isCycle_iff]; refine ⟨hp.concat hv' _, fun hmem => ?_⟩
        rw [Walk.edges_concat] at hmem; simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h | h
        · exact hv' (p.fst_mem_support_of_mem_edges h)
        · rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨-, rfl⟩
          · exact hv' (h1 ▸ p.end_mem_support)
          · have := Walk.nil_iff_length_eq.1 (Walk.isPath_iff_nil.1 hp); omega
      have hsp := sol (G c).Adj (fun _ _ h => h.symm) S (2 * n - 2) hlow
      refine mc n hn C hfree k (A.erase c) (by rw [card_erase_of_mem hc, hA]; rfl) (s + (2 * n - 2)) S fun X hXS => ?_
      have h1 := olo (fun x y => x ≠ y ∧ ∀ c ∈ A, ¬ (G c).Adj x y) (G c).Adj (fun x y => x ≠ y ∧ ∀ c' ∈ A.erase c, ¬ (G c').Adj x y)
        (fun x y ⟨hxy, hno⟩ => if hc' : (G c).Adj x y then .inr hc' else .inl ⟨hxy, fun c' hc'A => if e : c' = c then e ▸ hc' else hno c' (mem_erase.2 ⟨e, hc'A⟩)⟩) X
      have h2 := hU X (hXS.trans (filter_subset _ _)); have h3 := hsp X hXS; nlinarith
    have hcov : U ⊆ insert v (U.filter (fun u => v ≠ u ∧ ∀ c ∈ A, ¬ (G c).Adj v u) ∪ A.biUnion fun c => U.filter ((G c).Adj v)) := fun u hu => by
      by_cases huv : u = v
      · subst huv; exact mem_insert_self u _
      refine mem_insert_of_mem ?_
      by_cases hall : ∀ c ∈ A, ¬ (G c).Adj v u
      · exact mem_union_left _ (mem_filter.2 ⟨hu, Ne.symm huv, hall⟩)
      · push Not at hall; obtain ⟨c, hcA, hadj⟩ := hall; exact mem_union_right _ (mem_biUnion.2 ⟨c, hcA, mem_filter.2 ⟨hu, hadj⟩⟩)
    have hc1 := card_le_card hcov
    have hc2 := card_insert_le v (U.filter (fun u => v ≠ u ∧ ∀ c ∈ A, ¬ (G c).Adj v u) ∪ A.biUnion fun c => U.filter ((G c).Adj v))
    have hc3 := card_union_le (U.filter (fun u => v ≠ u ∧ ∀ c ∈ A, ¬ (G c).Adj v u)) (A.biUnion fun c => U.filter ((G c).Adj v))
    have hc4 := card_biUnion_le (s := A) (t := fun c => U.filter ((G c).Adj v))
    have hc5 : ∑ c ∈ A, #(U.filter ((G c).Adj v)) ≤ (k + 1) * bnd (2 * n - 2) (s + (2 * n - 2)) k := by simpa [hA] using sum_le_sum hS
    unfold dg at hv; dsimp only at hv; simp only [bnd]; omega

theorem OMA.solution : type_of% @Erdos554.erdos_554.variants.upper_bound := fun n hn k hk => Nat.sInf_le fun C => by_contra fun hcon => by
  push Not at hcon
  have h := mc n hn C (fun c ⟨f⟩ => (hcon c).false f) k univ (by simp) 0 univ fun X _ => by
    unfold oc dg
    rw [sum_eq_zero fun x _ => card_eq_zero.2 (by simp only [filter_eq_empty_iff]; exact fun y _ ⟨hxy, hno⟩ => hno (C.get x y hxy) (mem_univ _) ((TopEdgeLabeling.labelGraph_adj x y).2 ⟨hxy, rfl⟩))]
    exact Nat.zero_le _
  rw [card_univ, Fintype.card_fin] at h
  have hbnd : ∀ j s, bnd (2 * n - 2) s j + (2 * (s + j * (2 * n - 2)) + 1) ≤ 3 * (2 * (s + j * (2 * n - 2)) + 1) * j.factorial := fun j => by
    induction j with
    | zero => intro s; simp [bnd]; omega
    | succ j ih =>
      intro s; have h1 := ih (s + (2 * n - 2))
      rw [show s + (2 * n - 2) + j * (2 * n - 2) = s + (j + 1) * (2 * n - 2) by ring] at h1
      set M := 2 * (s + (j + 1) * (2 * n - 2)) + 1; have hs : 1 + 2 * s ≤ M := by dsimp [M]; nlinarith
      simp only [bnd]; rw [Nat.factorial_succ]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · have hM : 2 * (s + (2 * n - 2)) + 1 = M := by dsimp [M]; ring
        simp only [bnd, Nat.factorial_zero] at h1 ⊢; nlinarith
      · have : 1 ≤ j.factorial := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j); nlinarith
  have h0 := hbnd k 0; simp only [zero_add] at h0
  have hf : 1 ≤ k.factorial := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e2 : 2 * (m + 1) - 2 = 2 * m := by omega
  rw [e2] at h0 h
  have key : 3 * (2 * ((j + 1) * (2 * m)) + 1) ≤ 2 * (m + 1) * ((j + 3) * (j + 2)) := by nlinarith [Nat.mul_le_mul_left m (Nat.le_mul_self j)]
  rw [show (j + 1 + 2).factorial = (j + 3) * (j + 2) * (j + 1).factorial by rw [Nat.factorial_succ, Nat.factorial_succ]; ring] at h
  have := Nat.mul_le_mul_right (j + 1).factorial key; nlinarith

end
