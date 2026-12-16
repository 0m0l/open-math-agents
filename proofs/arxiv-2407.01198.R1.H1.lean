import OMAReductions.R_arxiv_2407_01198_R1
import Mathlib

namespace OMA.H1_arxiv_2407_01198

private def pathWeight {V A : Type} [AddCommGroup A] {G : SimpleGraph V}
    (wv : V → A) (we : Sym2 V → A) {u v : V} (p : G.Walk u v) : A :=
  (p.support.map wv).sum + (p.edges.map we).sum

private lemma pathWeight_nil {V A : Type} [AddCommGroup A] {G : SimpleGraph V}
    (wv : V → A) (we : Sym2 V → A) (u : V) :
    pathWeight wv we (SimpleGraph.Walk.nil : G.Walk u u) = wv u := by
  simp [pathWeight]

private lemma pathWeight_cons {V A : Type} [AddCommGroup A] {G : SimpleGraph V}
    (wv : V → A) (we : Sym2 V → A) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    pathWeight wv we (SimpleGraph.Walk.cons h p) = wv u + we s(u, v) + pathWeight wv we p := by
  unfold pathWeight
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons,
    List.map_cons, List.sum_cons]
  abel

private lemma pathWeight_concat {V A : Type} [AddCommGroup A] {G : SimpleGraph V}
    (wv : V → A) (we : Sym2 V → A) {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    pathWeight wv we (p.concat h) = pathWeight wv we p + we s(v, w) + wv w := by
  unfold pathWeight
  simp only [SimpleGraph.Walk.support_concat, SimpleGraph.Walk.edges_concat,
    List.concat_eq_append, List.map_append, List.sum_append,
    List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  abel

private lemma pathWeight_append {V A : Type} [AddCommGroup A] {G : SimpleGraph V}
    (wv : V → A) (we : Sym2 V → A) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    pathWeight wv we (p.append q) = pathWeight wv we p + pathWeight wv we q - wv v := by
  induction p with
  | nil =>
      simp only [SimpleGraph.Walk.nil_append, pathWeight_nil]
      abel
  | @cons a b c h p ih =>
      simp only [SimpleGraph.Walk.cons_append, pathWeight_cons, ih]
      abel

private lemma pathWeight_reverse {V A : Type} [AddCommGroup A] {G : SimpleGraph V}
    (wv : V → A) (we : Sym2 V → A) {u v : V} (p : G.Walk u v) :
    pathWeight wv we p.reverse = pathWeight wv we p := by
  unfold pathWeight
  rw [SimpleGraph.Walk.support_reverse, List.map_reverse, List.sum_reverse,
    SimpleGraph.Walk.edges_reverse, List.map_reverse, List.sum_reverse]

private lemma mem_support_append_iff {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) {a : V} :
    a ∈ (p.append q).support ↔ a ∈ p.support ∨ a ∈ q.support := by
  rw [SimpleGraph.Walk.support_append, List.mem_append]
  constructor
  · rintro (hp | hq)
    · exact Or.inl hp
    · exact Or.inr (List.mem_of_mem_tail hq)
  · rintro (hp | hq)
    · exact Or.inl hp
    · rw [← SimpleGraph.Walk.cons_tail_support q, List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact Or.inl p.end_mem_support
      · exact Or.inr hq'

private lemma isPath_append {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ a ∈ p.support, a ∈ q.support → a = v) :
    (p.append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
  have hqnodup : q.support.Nodup := hq.support_nodup
  rw [← SimpleGraph.Walk.cons_tail_support q, List.nodup_cons] at hqnodup
  refine ⟨hp.support_nodup, hqnodup.2, ?_⟩
  intro a ha b hb hab
  subst hab
  have hav : a = v := hinter a ha (List.mem_of_mem_tail hb)
  subst hav
  exact hqnodup.1 hb

private lemma mem_sub_of_forall_add_mem {A : Type*} [AddCommGroup A]
    {S : Finset A} {c : A} (h : ∀ s ∈ S, s + c ∈ S) :
    ∀ s ∈ S, s - c ∈ S := by
  classical
  have himg : S.image (· + c) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      exact h s hs
    · rw [Finset.card_image_of_injective S (add_left_injective c)]
  intro s hs
  rw [← himg] at hs
  rcases Finset.mem_image.mp hs with ⟨t, ht, htc⟩
  have hst : s - c = t := by
    rw [← htc]
    abel
  rwa [hst]

private def ZeroCycle {A : Type} [AddCommGroup A] {n : ℕ}
    (G : SimpleGraph (Fin n)) (wv : Fin n → A) (we : Sym2 (Fin n) → A) : Prop :=
  ∃ (u : Fin n) (c : G.Walk u u),
    c.IsCycle ∧ OMA.S_arxiv_2407_01198.cycleWeight G wv we c = 0

private def TypeA {n : ℕ} (U : Finset (Fin n)) (m : Fin n → ℕ) (q : ℕ) : Prop :=
  ∃ x ∈ U, 2 * q - 1 ≤ m x

private def TypeB {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) (m : Fin n → ℕ) (q : ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ 2 * q - 2 ≤ m x ∧ 2 * q - 2 ≤ m y ∧
    ∃ P : G.Walk x y, P.IsPath ∧ ∀ u ∈ P.support, u ∈ U

private def TypeC {A : Type} [AddCommGroup A] {n : ℕ}
    (G : SimpleGraph (Fin n)) (wv : Fin n → A) (we : Sym2 (Fin n) → A)
    (U : Finset (Fin n)) (m : Fin n → ℕ) (q r : ℕ) : Prop :=
  2 ≤ r ∧ r ≤ q ∧
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ 2 * (q - r) + 1 ≤ m x ∧ 2 * (q - r) + 1 ≤ m y ∧
    ∃ S : Finset A, S.card = r ∧
      ∀ s ∈ S, ∃ P : G.Walk x y, P.IsPath ∧ (∀ u ∈ P.support, u ∈ U) ∧
        pathWeight wv we P = s

private def TypeD {A : Type} [AddCommGroup A] {n : ℕ}
    (G : SimpleGraph (Fin n)) (wv : Fin n → A) (we : Sym2 (Fin n) → A)
    (U : Finset (Fin n)) (m : Fin n → ℕ) (q r : ℕ) : Prop :=
  2 ≤ r ∧ r < q ∧
  ∃ (x y z x' y' z' : Fin n),
    x ∈ U ∧ y ∈ U ∧ z ∈ U ∧ x' ∈ U ∧ y' ∈ U ∧ z' ∈ U ∧
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.Adj x z ∧ G.Adj y z ∧
    2 * (q - r) - 1 ≤ m x' ∧ 2 * (q - r) ≤ m y' ∧ 2 * (q - r) ≤ m z' ∧
    ∃ (Qx : G.Walk x x') (Qy : G.Walk y y') (Qz : G.Walk z z'),
      Qx.IsPath ∧ Qy.IsPath ∧ Qz.IsPath ∧
      (∀ u ∈ Qx.support, u ∈ U) ∧ (∀ u ∈ Qy.support, u ∈ U) ∧ (∀ u ∈ Qz.support, u ∈ U) ∧
      (∀ u, u ∈ Qx.support → u ∉ Qy.support) ∧
      (∀ u, u ∈ Qx.support → u ∉ Qz.support) ∧
      (∀ u, u ∈ Qy.support → u ∉ Qz.support) ∧
      ∃ S : Finset A, S.card = r ∧
        ∀ s ∈ S, ∃ P : G.Walk x y, P.IsPath ∧ (∀ u ∈ P.support, u ∈ U) ∧
          pathWeight wv we P = s ∧
          (∀ u ∈ P.support, u ∈ Qx.support → u = x) ∧
          (∀ u ∈ P.support, u ∈ Qy.support → u = y) ∧
          (∀ u ∈ P.support, u ∉ Qz.support)

private lemma typeD_adj_xz_step {A : Type} [AddCommGroup A] {n : ℕ}
    (G : SimpleGraph (Fin n)) (wv : Fin n → A) (we : Sym2 (Fin n) → A)
    (U : Finset (Fin n)) (m : Fin n → ℕ) (q r : ℕ)
    (hr2 : 2 ≤ r) (hrq : r < q)
    (v : Fin n) (hvU : v ∈ U)
    (x y z x' y' z' : Fin n)
    (hx'U' : x' ∈ U.erase v) (hy'U' : y' ∈ U.erase v) (hz'U' : z' ∈ U.erase v)
    (h_xz : G.Adj x z) (h_yz : G.Adj y z)
    (hvx' : G.Adj v x') (hvz' : G.Adj v z')
    (hmv : 2 * (q - (r + 1)) + 1 ≤ m v)
    (hmy' : 2 * (q - (r + 1)) + 1 ≤ m y')
    (hmz' : 2 * (q - (r + 1)) + 1 ≤ m z')
    (Qx : G.Walk x x') (Qy : G.Walk y y') (Qz : G.Walk z z')
    (hQx : Qx.IsPath) (hQy : Qy.IsPath) (hQz : Qz.IsPath)
    (hQxU' : ∀ u ∈ Qx.support, u ∈ U.erase v)
    (hQyU' : ∀ u ∈ Qy.support, u ∈ U.erase v)
    (hQzU' : ∀ u ∈ Qz.support, u ∈ U.erase v)
    (hQxQy : ∀ u, u ∈ Qx.support → u ∉ Qy.support)
    (hQxQz : ∀ u, u ∈ Qx.support → u ∉ Qz.support)
    (hQyQz : ∀ u, u ∈ Qy.support → u ∉ Qz.support)
    (S : Finset A) (hScard : S.card = r)
    (hS : ∀ s ∈ S, ∃ P : G.Walk x y, P.IsPath ∧ (∀ u ∈ P.support, u ∈ U.erase v) ∧
      pathWeight wv we P = s ∧
      (∀ u ∈ P.support, u ∈ Qx.support → u = x) ∧
      (∀ u ∈ P.support, u ∈ Qy.support → u = y) ∧
      (∀ u ∈ P.support, u ∉ Qz.support)) :
    ZeroCycle G wv we ∨ TypeC G wv we U m q (r + 1) := by
  classical
  have hy'U : y' ∈ U := Finset.mem_of_mem_erase hy'U'
  have hz'U : z' ∈ U := Finset.mem_of_mem_erase hz'U'
  have hvy'_ne : v ≠ y' := (Finset.mem_erase.mp hy'U').1.symm
  have hvz'_ne : v ≠ z' := (Finset.mem_erase.mp hz'U').1.symm
  have hz'y'_ne : z' ≠ y' := fun heq => hQyQz y' Qy.end_mem_support (heq ▸ Qz.end_mem_support)
  have hx'z'_ne : x' ≠ z' := fun heq => hQxQz x' Qx.end_mem_support (heq ▸ Qz.end_mem_support)
  have hQxU : ∀ u ∈ Qx.support, u ∈ U := fun u hu => Finset.mem_of_mem_erase (hQxU' u hu)
  have hQyU : ∀ u ∈ Qy.support, u ∈ U := fun u hu => Finset.mem_of_mem_erase (hQyU' u hu)
  have hQzU : ∀ u ∈ Qz.support, u ∈ U := fun u hu => Finset.mem_of_mem_erase (hQzU' u hu)
  have hv_not_Qx : v ∉ Qx.support := fun h => (Finset.mem_erase.mp (hQxU' v h)).1 rfl
  have hv_not_Qy : v ∉ Qy.support := fun h => (Finset.mem_erase.mp (hQyU' v h)).1 rfl
  have hv_not_Qz : v ∉ Qz.support := fun h => (Finset.mem_erase.mp (hQzU' v h)).1 rfl
  let qx : A := pathWeight wv we Qx - wv x
  let qy : A := pathWeight wv we Qy - wv y
  let qz : A := pathWeight wv we Qz - wv z
  let k_wy : A := wv v + we s(v, x') + qx + qy
  let c_wy : A := (we s(v, z') + qz + wv z + we s(z, x)) - (we s(v, x') + qx)
  let k_zy : A := qz + wv z + we s(z, x) + qy
  let c_zy : A := (wv z' + we s(z', v) + wv v + we s(v, x') + qx) - (qz + wv z + we s(z, x))
  let k_wz : A := wv v + we s(v, x') + qx + we s(y, z) + wv z + qz
  let e_wz : A := (we s(v, z') + wv z') - (we s(v, x') + qx + we s(y, z) + wv z + qz)
  have mk_wy1 : ∀ s ∈ S, ∃ W : G.Walk v y', W.IsPath ∧ (∀ u ∈ W.support, u ∈ U) ∧
      pathWeight wv we W = s + k_wy := by
    intro s hs
    obtain ⟨P, hP, hPU', hPw, hPQx, hPQy, hPQz⟩ := hS s hs
    have hPQy_path : (P.append Qy).IsPath := isPath_append hP hQy hPQy
    have hQxPQy_path : (Qx.reverse.append (P.append Qy)).IsPath := by
      refine isPath_append hQx.reverse hPQy_path ?_
      intro a haQx haPQy
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at haQx
      rw [mem_support_append_iff] at haPQy
      rcases haPQy with haP | haQy
      · exact hPQx a haP haQx
      · exact False.elim (hQxQy a haQx haQy)
    have hv_not : v ∉ (Qx.reverse.append (P.append Qy)).support := by
      rw [mem_support_append_iff, SimpleGraph.Walk.support_reverse, List.mem_reverse,
        mem_support_append_iff]
      rintro (h | h | h)
      · exact hv_not_Qx h
      · exact (Finset.mem_erase.mp (hPU' v h)).1 rfl
      · exact hv_not_Qy h
    let W : G.Walk v y' := SimpleGraph.Walk.cons hvx' (Qx.reverse.append (P.append Qy))
    refine ⟨W, hQxPQy_path.cons hv_not, ?_, ?_⟩
    · intro u hu
      simp only [W, SimpleGraph.Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact hvU
      · rw [mem_support_append_iff, SimpleGraph.Walk.support_reverse, List.mem_reverse,
          mem_support_append_iff] at hu'
        rcases hu' with h | h | h
        · exact hQxU u h
        · exact Finset.mem_of_mem_erase (hPU' u h)
        · exact hQyU u h
    · simp only [W, pathWeight_cons, pathWeight_append, pathWeight_reverse, hPw, qx, qy, k_wy]
      abel
  have mk_zy1 : ∀ s ∈ S, ∃ W : G.Walk z' y', W.IsPath ∧ (∀ u ∈ W.support, u ∈ U.erase v) ∧
      pathWeight wv we W = s + k_zy := by
    intro s hs
    obtain ⟨P, hP, hPU', hPw, _, hPQy, hPQz⟩ := hS s hs
    have hPQy_path : (P.append Qy).IsPath := isPath_append hP hQy hPQy
    have hz_not : z ∉ (P.append Qy).support := by
      rw [mem_support_append_iff]
      rintro (hzP | hzQy)
      · exact hPQz z hzP Qz.start_mem_support
      · exact hQyQz z hzQy Qz.start_mem_support
    have hzPQy_path : (SimpleGraph.Walk.cons h_xz.symm (P.append Qy)).IsPath :=
      hPQy_path.cons hz_not
    have hW_path : (Qz.reverse.append (SimpleGraph.Walk.cons h_xz.symm (P.append Qy))).IsPath := by
      refine isPath_append hQz.reverse hzPQy_path ?_
      intro a haQz ha2
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at haQz
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ha2
      rcases ha2 with rfl | haPQy
      · rfl
      · rw [mem_support_append_iff] at haPQy
        rcases haPQy with haP | haQy
        · exact False.elim (hPQz a haP haQz)
        · exact False.elim (hQyQz a haQy haQz)
    let W : G.Walk z' y' := Qz.reverse.append (SimpleGraph.Walk.cons h_xz.symm (P.append Qy))
    refine ⟨W, hW_path, ?_, ?_⟩
    · intro u hu
      simp only [W, mem_support_append_iff, SimpleGraph.Walk.support_reverse, List.mem_reverse,
        SimpleGraph.Walk.support_cons, List.mem_cons] at hu
      rcases hu with h | rfl | h | h
      · exact hQzU' u h
      · exact hQzU' u Qz.start_mem_support
      · exact hPU' u h
      · exact hQyU' u h
    · simp only [W, pathWeight_append, pathWeight_reverse, pathWeight_cons, hPw, qy, qz, k_zy]
      abel
  have mk_wy2 : ∀ s ∈ S, ∃ W : G.Walk v y', W.IsPath ∧ (∀ u ∈ W.support, u ∈ U) ∧
      pathWeight wv we W = s + k_wy + c_wy := by
    intro s hs
    obtain ⟨W₀, hW₀, hW₀U', hW₀w⟩ := mk_zy1 s hs
    have hv_not : v ∉ W₀.support := fun h => (Finset.mem_erase.mp (hW₀U' v h)).1 rfl
    refine ⟨SimpleGraph.Walk.cons hvz' W₀, hW₀.cons hv_not, ?_, ?_⟩
    · intro u hu
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact hvU
      · exact Finset.mem_of_mem_erase (hW₀U' u hu')
    · simp only [pathWeight_cons, hW₀w, k_wy, c_wy, k_zy]
      abel
  have mk_zy2 : ∀ s ∈ S, ∃ W : G.Walk z' y', W.IsPath ∧ (∀ u ∈ W.support, u ∈ U) ∧
      pathWeight wv we W = s + k_zy + c_zy := by
    intro s hs
    obtain ⟨P, hP, hPU', hPw, hPQx, hPQy, hPQz⟩ := hS s hs
    have hPQy_path : (P.append Qy).IsPath := isPath_append hP hQy hPQy
    have hQxPQy_path : (Qx.reverse.append (P.append Qy)).IsPath := by
      refine isPath_append hQx.reverse hPQy_path ?_
      intro a haQx haPQy
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at haQx
      rw [mem_support_append_iff] at haPQy
      rcases haPQy with haP | haQy
      · exact hPQx a haP haQx
      · exact False.elim (hQxQy a haQx haQy)
    have hv_not : v ∉ (Qx.reverse.append (P.append Qy)).support := by
      rw [mem_support_append_iff, SimpleGraph.Walk.support_reverse, List.mem_reverse,
        mem_support_append_iff]
      rintro (h | h | h)
      · exact hv_not_Qx h
      · exact (Finset.mem_erase.mp (hPU' v h)).1 rfl
      · exact hv_not_Qy h
    let W₁ : G.Walk v y' := SimpleGraph.Walk.cons hvx' (Qx.reverse.append (P.append Qy))
    have hz'_not : z' ∉ W₁.support := by
      simp only [W₁, SimpleGraph.Walk.support_cons, List.mem_cons, mem_support_append_iff,
        SimpleGraph.Walk.support_reverse, List.mem_reverse]
      rintro (h | h | h | h)
      · exact hvz'_ne h.symm
      · exact hQxQz z' h Qz.end_mem_support
      · exact hPQz z' h Qz.end_mem_support
      · exact hQyQz z' h Qz.end_mem_support
    refine ⟨SimpleGraph.Walk.cons hvz'.symm W₁, (hQxPQy_path.cons hv_not).cons hz'_not, ?_, ?_⟩
    · intro u hu
      simp only [W₁, SimpleGraph.Walk.support_cons, List.mem_cons, mem_support_append_iff,
        SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
      rcases hu with rfl | rfl | h | h | h
      · exact hz'U
      · exact hvU
      · exact hQxU u h
      · exact Finset.mem_of_mem_erase (hPU' u h)
      · exact hQyU u h
    · simp only [W₁, pathWeight_cons, pathWeight_append, pathWeight_reverse, hPw,
        qx, qy, qz, k_zy, c_zy]
      abel
  have mk_big : ∀ s ∈ S, ∃ B : G.Walk x' z', B.IsPath ∧ (∀ u ∈ B.support, u ∈ U.erase v) ∧
      pathWeight wv we B = qx + s + we s(y, z) + wv z + qz := by
    intro s hs
    obtain ⟨P, hP, hPU', hPw, hPQx, _, hPQz⟩ := hS s hs
    have hy_not_Qz : y ∉ Qz.support := hQyQz y Qy.start_mem_support
    have hyQz_path : (SimpleGraph.Walk.cons h_yz Qz).IsPath := hQz.cons hy_not_Qz
    have hPyQz_path : (P.append (SimpleGraph.Walk.cons h_yz Qz)).IsPath := by
      refine isPath_append hP hyQz_path ?_
      intro a haP ha2
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ha2
      rcases ha2 with rfl | haQz
      · rfl
      · exact False.elim (hPQz a haP haQz)
    have hB_path : (Qx.reverse.append (P.append (SimpleGraph.Walk.cons h_yz Qz))).IsPath := by
      refine isPath_append hQx.reverse hPyQz_path ?_
      intro a haQx ha2
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at haQx
      simp only [mem_support_append_iff, SimpleGraph.Walk.support_cons, List.mem_cons] at ha2
      rcases ha2 with haP | rfl | haQz
      · exact hPQx a haP haQx
      · exact False.elim (hQxQy a haQx Qy.start_mem_support)
      · exact False.elim (hQxQz a haQx haQz)
    let B : G.Walk x' z' := Qx.reverse.append (P.append (SimpleGraph.Walk.cons h_yz Qz))
    refine ⟨B, hB_path, ?_, ?_⟩
    · intro u hu
      simp only [B, mem_support_append_iff, SimpleGraph.Walk.support_reverse, List.mem_reverse,
        SimpleGraph.Walk.support_cons, List.mem_cons] at hu
      rcases hu with h | h | rfl | h
      · exact hQxU' u h
      · exact hPU' u h
      · exact hQyU' u Qy.start_mem_support
      · exact hQzU' u h
    · simp only [B, pathWeight_append, pathWeight_reverse, pathWeight_cons, hPw, qx, qz]
      abel
  by_cases h1 : ∀ s ∈ S, s + c_wy ∈ S
  · by_cases h2 : ∀ s ∈ S, s + c_zy ∈ S
    · by_cases h3 : e_wz ∈ S
      · have h1' : ∀ s ∈ S, s - c_wy ∈ S := mem_sub_of_forall_add_mem h1
        have h2' : ∀ s ∈ S, s - c_zy ∈ S := mem_sub_of_forall_add_mem h2
        have hs0 : e_wz - c_zy - c_wy ∈ S := h1' _ (h2' _ h3)
        obtain ⟨B, hB, hBU', hBw⟩ := mk_big (e_wz - c_zy - c_wy) hs0
        have hv_not_B : v ∉ B.support := fun h => (Finset.mem_erase.mp (hBU' v h)).1 rfl
        obtain ⟨hCyc, hCyc_w⟩ :=
          OMA.R_arxiv_2407_01198_R1.cons_concat_isCycle_and_weight wv we B hB hx'z'_ne
            hv_not_B hvx' hvz'.symm
        refine Or.inl ⟨v, SimpleGraph.Walk.cons hvx' (B.concat hvz'.symm), hCyc, ?_⟩
        rw [hCyc_w]
        change pathWeight wv we B + wv v + we s(v, x') + we s(z', v) = 0
        rw [hBw]
        have hs_swap : s(z', v) = s(v, z') := Sym2.eq_swap
        simp only [e_wz, c_zy, c_wy, hs_swap]
        abel
      · refine Or.inr ⟨by omega, by omega, v, hvU, z', hz'U, hvz'_ne, hmv, hmz',
          insert (e_wz + k_wz) (S.image (· + k_wz)), ?_, ?_⟩
        · have hnot : e_wz + k_wz ∉ S.image (· + k_wz) := by
            rw [Finset.mem_image]
            rintro ⟨s, hs, heq⟩
            have : s = e_wz := add_right_cancel heq
            exact h3 (this ▸ hs)
          rw [Finset.card_insert_of_notMem hnot,
            Finset.card_image_of_injective S (add_left_injective k_wz), hScard]
        · intro t ht
          rw [Finset.mem_insert, Finset.mem_image] at ht
          rcases ht with rfl | ⟨s, hs, rfl⟩
          · refine ⟨SimpleGraph.Walk.cons hvz' SimpleGraph.Walk.nil, by simp [hvz'_ne], ?_, ?_⟩
            · intro u hu
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · exact hvU
              · exact hz'U
            · simp only [pathWeight_cons, pathWeight_nil, e_wz, k_wz]
              abel
          · obtain ⟨B, hB, hBU', hBw⟩ := mk_big s hs
            have hv_not_B : v ∉ B.support := fun h => (Finset.mem_erase.mp (hBU' v h)).1 rfl
            refine ⟨SimpleGraph.Walk.cons hvx' B, hB.cons hv_not_B, ?_, ?_⟩
            · intro u hu
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
              rcases hu with rfl | hu'
              · exact hvU
              · exact Finset.mem_of_mem_erase (hBU' u hu')
            · simp only [pathWeight_cons, hBw, k_wz]
              abel
    · push Not at h2
      rcases h2 with ⟨s0, hs0, hs0_not⟩
      refine Or.inr ⟨by omega, by omega, z', hz'U, y', hy'U, hz'y'_ne, hmz', hmy',
        insert (s0 + k_zy + c_zy) (S.image (· + k_zy)), ?_, ?_⟩
      · have hnot : s0 + k_zy + c_zy ∉ S.image (· + k_zy) := by
          rw [Finset.mem_image]
          rintro ⟨s, hs, heq⟩
          have : s = s0 + c_zy := by
            have hsub := sub_eq_zero.mpr heq
            apply sub_eq_zero.mp
            calc s - (s0 + c_zy) = (s + k_zy) - (s0 + k_zy + c_zy) := by abel
              _ = 0 := hsub
          exact hs0_not (this ▸ hs)
        rw [Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective S (add_left_injective k_zy), hScard]
      · intro t ht
        rw [Finset.mem_insert, Finset.mem_image] at ht
        rcases ht with rfl | ⟨s, hs, rfl⟩
        · exact mk_zy2 s0 hs0
        · obtain ⟨W, hW, hWU', hWw⟩ := mk_zy1 s hs
          exact ⟨W, hW, fun u hu => Finset.mem_of_mem_erase (hWU' u hu), hWw⟩
  · push Not at h1
    rcases h1 with ⟨s0, hs0, hs0_not⟩
    refine Or.inr ⟨by omega, by omega, v, hvU, y', hy'U, hvy'_ne, hmv, hmy',
      insert (s0 + k_wy + c_wy) (S.image (· + k_wy)), ?_, ?_⟩
    · have hnot : s0 + k_wy + c_wy ∉ S.image (· + k_wy) := by
        rw [Finset.mem_image]
        rintro ⟨s, hs, heq⟩
        have : s = s0 + c_wy := by
          have hsub := sub_eq_zero.mpr heq
          apply sub_eq_zero.mp
          calc s - (s0 + c_wy) = (s + k_wy) - (s0 + k_wy + c_wy) := by abel
            _ = 0 := hsub
        exact hs0_not (this ▸ hs)
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective S (add_left_injective k_wy), hScard]
    · intro t ht
      rw [Finset.mem_insert, Finset.mem_image] at ht
      rcases ht with rfl | ⟨s, hs, rfl⟩
      · exact mk_wy2 s0 hs0
      · exact mk_wy1 s hs

private lemma deficit_induction_general {A : Type} [AddCommGroup A] [Fintype A]
    (hq3 : 3 ≤ Fintype.card A) {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wv : Fin n → A) (we : Sym2 (Fin n) → A) :
    ∀ (k : ℕ) (U : Finset (Fin n)) (m : Fin n → ℕ),
      U.card = k → U.Nonempty →
      (∀ u ∈ U, 2 * Fintype.card A - 1 ≤ (U.filter (fun w => G.Adj u w)).card + m u) →
      ZeroCycle G wv we ∨
        TypeA U m (Fintype.card A) ∨
        TypeB G U m (Fintype.card A) ∨
        (∃ r, TypeC G wv we U m (Fintype.card A) r) ∨
        (∃ r, TypeD G wv we U m (Fintype.card A) r) := by
  classical
  set q := Fintype.card A with hq_def
  intro k
  induction k with
  | zero =>
      intro U _ hcard hne _
      exact False.elim (Finset.card_ne_zero.mpr hne hcard)
  | succ k ih =>
      intro U m hcard hne hdeg
      obtain ⟨v, hvU, hv_max⟩ := Finset.exists_max_image U m hne
      by_cases hk0 : k = 0
      · subst hk0
        have hU_eq : U = {v} := by
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
          rw [hz] at hvU ⊢
          rw [Finset.mem_singleton.mp hvU]
        have hfilt_empty : U.filter (fun w => G.Adj v w) = ∅ := by
          rw [hU_eq]
          ext w
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨hw_eq, hadj⟩
          subst hw_eq
          exact G.loopless.irrefl w hadj
        have hmv : 2 * q - 1 ≤ m v := by
          have hd := hdeg v hvU
          rw [hfilt_empty, Finset.card_empty, zero_add] at hd
          exact hd
        exact Or.inr (Or.inl ⟨v, hvU, hmv⟩)
      · let U' : Finset (Fin n) := U.erase v
        have hcard' : U'.card = k := by
          rw [Finset.card_erase_of_mem hvU, hcard]
          omega
        have hne' : U'.Nonempty := Finset.card_pos.mp (by omega)
        let m' : Fin n → ℕ := fun u => if G.Adj v u then m u + 1 else m u
        have hdeg' : ∀ u ∈ U', 2 * q - 1 ≤ (U'.filter (fun w => G.Adj u w)).card + m' u := by
          intro u hu'
          have huU : u ∈ U := Finset.mem_of_mem_erase hu'
          have hd := hdeg u huU
          by_cases hadj : G.Adj v u
          · have hadj' : G.Adj u v := hadj.symm
            have hv_in : v ∈ U.filter (fun w => G.Adj u w) :=
              Finset.mem_filter.mpr ⟨hvU, hadj'⟩
            have hfeq : U'.filter (fun w => G.Adj u w) =
                (U.filter (fun w => G.Adj u w)).erase v := by
              ext w
              simp only [U', Finset.mem_filter, Finset.mem_erase]
              tauto
            have hfc : (U'.filter (fun w => G.Adj u w)).card + 1 =
                (U.filter (fun w => G.Adj u w)).card := by
              rw [hfeq]
              exact Finset.card_erase_add_one hv_in
            simp only [m', if_pos hadj]
            omega
          · have hadj' : ¬ G.Adj u v := fun h => hadj h.symm
            have hfeq : U'.filter (fun w => G.Adj u w) = U.filter (fun w => G.Adj u w) := by
              ext w
              simp only [U', Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hwU⟩, hwu⟩; exact ⟨hwU, hwu⟩
              · rintro ⟨hwU, hwu⟩
                refine ⟨⟨?_, hwU⟩, hwu⟩
                rintro rfl
                exact hadj' hwu
            simp only [m', if_neg hadj, hfeq]
            exact hd
        rcases ih U' m' hcard' hne' hdeg' with hCyc | hA | hB | ⟨r, hC⟩ | ⟨r, hD⟩
        · exact Or.inl hCyc
        · -- TypeA in U'
          rcases hA with ⟨x, hxU', hmx'⟩
          have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
          have hxv : x ≠ v := (Finset.mem_erase.mp hxU').1
          by_cases hadj : G.Adj v x
          · simp only [m', if_pos hadj] at hmx'
            have hmx2 : 2 * q - 2 ≤ m x := by omega
            have hmv2 : 2 * q - 2 ≤ m v := le_trans hmx2 (hv_max x hxU)
            let P : G.Walk x v := SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil
            have hP_path : P.IsPath := by simp [P, hxv]
            have hP_U : ∀ w ∈ P.support, w ∈ U := by
              intro w hw
              simp only [P, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · exact hxU
              · exact hvU
            exact Or.inr (Or.inr (Or.inl ⟨x, hxU, v, hvU, hxv, hmx2, hmv2, P, hP_path, hP_U⟩))
          · simp only [m', if_neg hadj] at hmx'
            exact Or.inr (Or.inl ⟨x, hxU, hmx'⟩)
        · -- TypeB in U'
          rcases hB with ⟨x, hxU', y, hyU', hxy, hmx', hmy', P, hP_path, hP_U'⟩
          have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
          have hyU : y ∈ U := Finset.mem_of_mem_erase hyU'
          have hxv : x ≠ v := (Finset.mem_erase.mp hxU').1
          have hyv_ne : y ≠ v := (Finset.mem_erase.mp hyU').1
          have hv_not_P : v ∉ P.support := fun hv => (Finset.mem_erase.mp (hP_U' v hv)).1 rfl
          have hP_U : ∀ w ∈ P.support, w ∈ U := fun w hw => Finset.mem_of_mem_erase (hP_U' w hw)
          by_cases hvx : G.Adj v x
          · by_cases hvy : G.Adj v y
            · simp only [m', if_pos hvx] at hmx'
              simp only [m', if_pos hvy] at hmy'
              have hmx3 : 2 * (q - 2) + 1 ≤ m x := by omega
              have hmy3 : 2 * (q - 2) + 1 ≤ m y := by omega
              have hmv3 : 2 * (q - 2) + 1 ≤ m v := le_trans hmx3 (hv_max x hxU)
              let P_vxvy : G.Walk x y :=
                SimpleGraph.Walk.cons hvx.symm
                  (SimpleGraph.Walk.cons hvy SimpleGraph.Walk.nil)
              have hP_vxvy_path : P_vxvy.IsPath := by
                rw [SimpleGraph.Walk.cons_isPath_iff]
                refine ⟨by simp [hvy.ne], ?_⟩
                simp [hxv, hxy]
              have hP_vxvy_U : ∀ w ∈ P_vxvy.support, w ∈ U := by
                intro w hw
                simp only [P_vxvy, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl
                · exact hxU
                · exact hvU
                · exact hyU
              let P_vxP : G.Walk v y := SimpleGraph.Walk.cons hvx P
              have hP_vxP_path : P_vxP.IsPath := hP_path.cons hv_not_P
              have hP_vxP_U : ∀ w ∈ P_vxP.support, w ∈ U := by
                intro w hw
                simp only [P_vxP, SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                rcases hw with rfl | hw'
                · exact hvU
                · exact hP_U w hw'
              let P_vy : G.Walk v y := SimpleGraph.Walk.cons hvy SimpleGraph.Walk.nil
              have hP_vy_path : P_vy.IsPath := by simp [P_vy, hvy.ne]
              have hP_vy_U : ∀ w ∈ P_vy.support, w ∈ U := by
                intro w hw
                simp only [P_vy, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl
                · exact hvU
                · exact hyU
              let P_Pyv : G.Walk x v := P.concat hvy.symm
              have hP_Pyv_path : P_Pyv.IsPath := hP_path.concat hv_not_P hvy.symm
              have hP_Pyv_U : ∀ w ∈ P_Pyv.support, w ∈ U := by
                intro w hw
                simp only [P_Pyv, SimpleGraph.Walk.support_concat,
                  List.mem_append, List.mem_singleton] at hw
                rcases hw with hw' | rfl
                · exact hP_U w hw'
                · exact hvU
              let P_xv : G.Walk x v := SimpleGraph.Walk.cons hvx.symm SimpleGraph.Walk.nil
              have hP_xv_path : P_xv.IsPath := by simp [P_xv, hxv]
              have hP_xv_U : ∀ w ∈ P_xv.support, w ∈ U := by
                intro w hw
                simp only [P_xv, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl
                · exact hxU
                · exact hvU
              by_cases heq1 : pathWeight wv we P = pathWeight wv we P_vxvy
              · by_cases heq2 : pathWeight wv we P_vxP = pathWeight wv we P_vy
                · by_cases heq3 : pathWeight wv we P_Pyv = pathWeight wv we P_xv
                  · obtain ⟨hCyc, hCyc_w⟩ :=
                      OMA.R_arxiv_2407_01198_R1.cons_concat_isCycle_and_weight
                        wv we P hP_path hxy hv_not_P hvx hvy.symm
                    refine Or.inl ⟨v, SimpleGraph.Walk.cons hvx (P.concat hvy.symm), hCyc, ?_⟩
                    rw [hCyc_w]
                    change pathWeight wv we P + wv v + we s(v, x) + we s(y, v) = 0
                    have hs_xv : s(x, v) = s(v, x) := Sym2.eq_swap
                    have hs_vy : s(v, y) = s(y, v) := Sym2.eq_swap
                    have hw1 : pathWeight wv we P_vxvy =
                        wv x + wv v + wv y + we s(v, x) + we s(y, v) := by
                      simp only [P_vxvy, pathWeight_cons, pathWeight_nil, hs_xv, hs_vy]
                      abel
                    have hw2a : pathWeight wv we P_vxP =
                        wv v + we s(v, x) + pathWeight wv we P := by
                      simp only [P_vxP, pathWeight_cons]
                    have hw2b : pathWeight wv we P_vy = wv v + wv y + we s(y, v) := by
                      simp only [P_vy, pathWeight_cons, pathWeight_nil, hs_vy]
                      abel
                    have hw3a : pathWeight wv we P_Pyv =
                        pathWeight wv we P + we s(y, v) + wv v := by
                      simp only [P_Pyv, pathWeight_concat]
                    have hw3b : pathWeight wv we P_xv = wv x + wv v + we s(v, x) := by
                      simp only [P_xv, pathWeight_cons, pathWeight_nil, hs_xv]
                      abel
                    have hE1 : (wv x + wv v + wv y + we s(v, x) + we s(y, v)) -
                        pathWeight wv we P = 0 := by rw [← hw1, ← heq1, sub_self]
                    have hE2 : (wv v + we s(v, x) + pathWeight wv we P) -
                        (wv v + wv y + we s(y, v)) = 0 := by rw [← hw2a, ← hw2b, heq2, sub_self]
                    have hE3 : (pathWeight wv we P + we s(y, v) + wv v) -
                        (wv x + wv v + we s(v, x)) = 0 := by rw [← hw3a, ← hw3b, heq3, sub_self]
                    calc
                      pathWeight wv we P + wv v + we s(v, x) + we s(y, v)
                        = ((wv x + wv v + wv y + we s(v, x) + we s(y, v)) - pathWeight wv we P) +
                            ((wv v + we s(v, x) + pathWeight wv we P) - (wv v + wv y + we s(y, v))) +
                            ((pathWeight wv we P + we s(y, v) + wv v) - (wv x + wv v + we s(v, x))) := by
                          abel
                      _ = 0 := by rw [hE1, hE2, hE3, add_zero, add_zero]
                  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨2, le_rfl, by omega,
                      x, hxU, v, hvU, hxv, hmx3, hmv3,
                      {pathWeight wv we P_Pyv, pathWeight wv we P_xv},
                      Finset.card_pair heq3, ?_⟩)))
                    intro s hs
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                    rcases hs with rfl | rfl
                    · exact ⟨P_Pyv, hP_Pyv_path, hP_Pyv_U, rfl⟩
                    · exact ⟨P_xv, hP_xv_path, hP_xv_U, rfl⟩
                · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨2, le_rfl, by omega,
                    v, hvU, y, hyU, hyv_ne.symm, hmv3, hmy3,
                    {pathWeight wv we P_vxP, pathWeight wv we P_vy},
                    Finset.card_pair heq2, ?_⟩)))
                  intro s hs
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                  rcases hs with rfl | rfl
                  · exact ⟨P_vxP, hP_vxP_path, hP_vxP_U, rfl⟩
                  · exact ⟨P_vy, hP_vy_path, hP_vy_U, rfl⟩
              · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨2, le_rfl, by omega,
                  x, hxU, y, hyU, hxy, hmx3, hmy3,
                  {pathWeight wv we P, pathWeight wv we P_vxvy},
                  Finset.card_pair heq1, ?_⟩)))
                intro s hs
                simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                rcases hs with rfl | rfl
                · exact ⟨P, hP_path, hP_U, rfl⟩
                · exact ⟨P_vxvy, hP_vxvy_path, hP_vxvy_U, rfl⟩
            · simp only [m', if_neg hvy] at hmy'
              have hmv2 : 2 * q - 2 ≤ m v := le_trans hmy' (hv_max y hyU)
              let P' : G.Walk v y := SimpleGraph.Walk.cons hvx P
              have hP'_U : ∀ w ∈ P'.support, w ∈ U := by
                intro w hw
                simp only [P', SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                rcases hw with rfl | hw'
                · exact hvU
                · exact hP_U w hw'
              exact Or.inr (Or.inr (Or.inl ⟨v, hvU, y, hyU, hyv_ne.symm, hmv2, hmy',
                P', hP_path.cons hv_not_P, hP'_U⟩))
          · simp only [m', if_neg hvx] at hmx'
            by_cases hvy : G.Adj v y
            · have hmv2 : 2 * q - 2 ≤ m v := le_trans hmx' (hv_max x hxU)
              let P' : G.Walk x v := P.concat hvy.symm
              have hP'_U : ∀ w ∈ P'.support, w ∈ U := by
                intro w hw
                simp only [P', SimpleGraph.Walk.support_concat,
                  List.mem_append, List.mem_singleton] at hw
                rcases hw with hw' | rfl
                · exact hP_U w hw'
                · exact hvU
              exact Or.inr (Or.inr (Or.inl ⟨x, hxU, v, hvU, hxv, hmx', hmv2,
                P', hP_path.concat hv_not_P hvy.symm, hP'_U⟩))
            · simp only [m', if_neg hvy] at hmy'
              exact Or.inr (Or.inr (Or.inl ⟨x, hxU, y, hyU, hxy, hmx', hmy', P, hP_path, hP_U⟩))
        · -- TypeC of rank r in U'
          rcases hC with ⟨hr2, hrq, x, hxU', y, hyU', hxy, hmx', hmy', S, hScard, hS⟩
          have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
          have hyU : y ∈ U := Finset.mem_of_mem_erase hyU'
          have hxv : x ≠ v := (Finset.mem_erase.mp hxU').1
          have hyv_ne : y ≠ v := (Finset.mem_erase.mp hyU').1
          by_cases hvx : G.Adj v x
          · by_cases hvy : G.Adj v y
            · by_cases hr_eq : r = q
              · have hSuniv : S = Finset.univ := by
                  apply Finset.eq_univ_of_card
                  rw [hScard, hr_eq, hq_def]
                let target : A := -(wv v + we s(v, x) + we s(y, v))
                have htS : target ∈ S := by rw [hSuniv]; exact Finset.mem_univ _
                obtain ⟨P, hP, hPU', hPw⟩ := hS target htS
                have hv_not_P : v ∉ P.support := fun hv => (Finset.mem_erase.mp (hPU' v hv)).1 rfl
                obtain ⟨hCyc, hCyc_w⟩ :=
                  OMA.R_arxiv_2407_01198_R1.cons_concat_isCycle_and_weight
                    wv we P hP hxy hv_not_P hvx hvy.symm
                refine Or.inl ⟨v, SimpleGraph.Walk.cons hvx (P.concat hvy.symm), hCyc, ?_⟩
                rw [hCyc_w]
                change pathWeight wv we P + wv v + we s(v, x) + we s(y, v) = 0
                rw [hPw]
                simp only [target]
                abel
              · have hr_lt : r < q := by omega
                simp only [m', if_pos hvx] at hmx'
                simp only [m', if_pos hvy] at hmy'
                have hmxD : 2 * (q - r) - 1 ≤ m x := by omega
                have hmyD : 2 * (q - r) ≤ m y := by omega
                have hmvD : 2 * (q - r) ≤ m v := le_trans hmyD (hv_max y hyU)
                refine Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr2, hr_lt,
                  x, y, v, x, y, v, hxU, hyU, hvU, hxU, hyU, hvU,
                  hxy, hxv, hyv_ne, hvx.symm, hvy.symm, hmxD, hmyD, hmvD,
                  SimpleGraph.Walk.nil, SimpleGraph.Walk.nil, SimpleGraph.Walk.nil,
                  SimpleGraph.Walk.IsPath.nil, SimpleGraph.Walk.IsPath.nil,
                  SimpleGraph.Walk.IsPath.nil, ?_, ?_, ?_, ?_, ?_, ?_, S, hScard, ?_⟩)))
                · intro u hu; simp at hu; subst hu; exact hxU
                · intro u hu; simp at hu; subst hu; exact hyU
                · intro u hu; simp at hu; subst hu; exact hvU
                · intro u hu1 hu2; simp at hu1 hu2; exact hxy (hu1.symm.trans hu2)
                · intro u hu1 hu2; simp at hu1 hu2; exact hxv (hu1.symm.trans hu2)
                · intro u hu1 hu2; simp at hu1 hu2; exact hyv_ne (hu1.symm.trans hu2)
                · intro s hs
                  obtain ⟨P, hP, hPU', hPw⟩ := hS s hs
                  refine ⟨P, hP, fun u hu => Finset.mem_of_mem_erase (hPU' u hu), hPw,
                    ?_, ?_, ?_⟩
                  · intro u _ huQx; simpa using huQx
                  · intro u _ huQy; simpa using huQy
                  · intro u huP huQz
                    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at huQz
                    subst huQz
                    exact (Finset.mem_erase.mp (hPU' u huP)).1 rfl
            · simp only [m', if_neg hvy] at hmy'
              have hmvC : 2 * (q - r) + 1 ≤ m v := le_trans hmy' (hv_max y hyU)
              let sh : A := wv v + we s(v, x)
              refine Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr2, hrq,
                v, hvU, y, hyU, hyv_ne.symm, hmvC, hmy', S.image (· + sh),
                by rw [Finset.card_image_of_injective S (add_left_injective sh), hScard], ?_⟩)))
              intro t ht
              rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
              obtain ⟨P, hP, hPU', hPw⟩ := hS s hs
              have hv_not_P : v ∉ P.support := fun hv => (Finset.mem_erase.mp (hPU' v hv)).1 rfl
              refine ⟨SimpleGraph.Walk.cons hvx P, hP.cons hv_not_P, ?_, ?_⟩
              · intro u hu
                simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
                rcases hu with rfl | hu'
                · exact hvU
                · exact Finset.mem_of_mem_erase (hPU' u hu')
              · simp only [pathWeight_cons, hPw, sh]
                abel
          · simp only [m', if_neg hvx] at hmx'
            by_cases hvy : G.Adj v y
            · have hmvC : 2 * (q - r) + 1 ≤ m v := le_trans hmx' (hv_max x hxU)
              let sh : A := we s(y, v) + wv v
              refine Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr2, hrq,
                x, hxU, v, hvU, hxv, hmx', hmvC, S.image (· + sh),
                by rw [Finset.card_image_of_injective S (add_left_injective sh), hScard], ?_⟩)))
              intro t ht
              rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
              obtain ⟨P, hP, hPU', hPw⟩ := hS s hs
              have hv_not_P : v ∉ P.support := fun hv => (Finset.mem_erase.mp (hPU' v hv)).1 rfl
              refine ⟨P.concat hvy.symm, hP.concat hv_not_P hvy.symm, ?_, ?_⟩
              · intro u hu
                simp only [SimpleGraph.Walk.support_concat,
                  List.mem_append, List.mem_singleton] at hu
                rcases hu with hu' | rfl
                · exact Finset.mem_of_mem_erase (hPU' u hu')
                · exact hvU
              · simp only [pathWeight_concat, hPw, sh]
                abel
            · simp only [m', if_neg hvy] at hmy'
              refine Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr2, hrq,
                x, hxU, y, hyU, hxy, hmx', hmy', S, hScard, ?_⟩)))
              intro s hs
              obtain ⟨P, hP, hPU', hPw⟩ := hS s hs
              exact ⟨P, hP, fun u hu => Finset.mem_of_mem_erase (hPU' u hu), hPw⟩
        · -- TypeD of rank r in U'
          rcases hD with ⟨hr2, hrq, x, y, z, x', y', z',
            hxU', hyU', hzU', hx'U', hy'U', hz'U',
            hxy, hxz, hyz, h_xz, h_yz, hmx', hmy', hmz',
            Qx, Qy, Qz, hQx, hQy, hQz, hQxU', hQyU', hQzU',
            hQxQy, hQxQz, hQyQz, S, hScard, hS⟩
          have hxU : x ∈ U := Finset.mem_of_mem_erase hxU'
          have hyU : y ∈ U := Finset.mem_of_mem_erase hyU'
          have hzU : z ∈ U := Finset.mem_of_mem_erase hzU'
          have hx'U : x' ∈ U := Finset.mem_of_mem_erase hx'U'
          have hy'U : y' ∈ U := Finset.mem_of_mem_erase hy'U'
          have hz'U : z' ∈ U := Finset.mem_of_mem_erase hz'U'
          have hQxU : ∀ u ∈ Qx.support, u ∈ U := fun u hu => Finset.mem_of_mem_erase (hQxU' u hu)
          have hQyU : ∀ u ∈ Qy.support, u ∈ U := fun u hu => Finset.mem_of_mem_erase (hQyU' u hu)
          have hQzU : ∀ u ∈ Qz.support, u ∈ U := fun u hu => Finset.mem_of_mem_erase (hQzU' u hu)
          have hv_not_Qx : v ∉ Qx.support := fun h => (Finset.mem_erase.mp (hQxU' v h)).1 rfl
          have hv_not_Qy : v ∉ Qy.support := fun h => (Finset.mem_erase.mp (hQyU' v h)).1 rfl
          have hv_not_Qz : v ∉ Qz.support := fun h => (Finset.mem_erase.mp (hQzU' v h)).1 rfl
          by_cases hvz' : G.Adj v z'
          · by_cases hvx' : G.Adj v x'
            · -- Branch 5.1: v adj to x' and z' (regardless of y')
              simp only [m', if_pos hvz'] at hmz'
              have hmz_new : 2 * (q - (r + 1)) + 1 ≤ m z' := by omega
              have hmy_new : 2 * (q - (r + 1)) + 1 ≤ m y' := by
                by_cases hvy' : G.Adj v y'
                · simp only [m', if_pos hvy'] at hmy'; omega
                · simp only [m', if_neg hvy'] at hmy'; omega
              have hmv_new : 2 * (q - (r + 1)) + 1 ≤ m v := le_trans hmy_new (hv_max y' hy'U)
              rcases typeD_adj_xz_step G wv we U m q r hr2 hrq v hvU x y z x' y' z'
                hx'U' hy'U' hz'U' h_xz h_yz hvx' hvz' hmv_new hmy_new hmz_new
                Qx Qy Qz hQx hQy hQz hQxU' hQyU' hQzU' hQxQy hQxQz hQyQz S hScard hS with
                hCyc | hCnew
              · exact Or.inl hCyc
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r + 1, hCnew⟩)))
            · by_cases hvy' : G.Adj v y'
              · -- Branch 5.2: v adj to y' and z', not x' (swap x and y!)
                simp only [m', if_neg hvx'] at hmx'
                simp only [m', if_pos hvz'] at hmz'
                have hmx_new : 2 * (q - (r + 1)) + 1 ≤ m x' := by omega
                have hmz_new : 2 * (q - (r + 1)) + 1 ≤ m z' := by omega
                have hmv_new : 2 * (q - (r + 1)) + 1 ≤ m v := le_trans hmx_new (hv_max x' hx'U)
                have hS_rev : ∀ s ∈ S, ∃ P : G.Walk y x, P.IsPath ∧
                    (∀ u ∈ P.support, u ∈ U.erase v) ∧ pathWeight wv we P = s ∧
                    (∀ u ∈ P.support, u ∈ Qy.support → u = y) ∧
                    (∀ u ∈ P.support, u ∈ Qx.support → u = x) ∧
                    (∀ u ∈ P.support, u ∉ Qz.support) := by
                  intro s hs
                  obtain ⟨P, hP, hPU', hPw, hPQx, hPQy, hPQz⟩ := hS s hs
                  refine ⟨P.reverse, hP.reverse, ?_, by rw [pathWeight_reverse, hPw],
                    ?_, ?_, ?_⟩
                  · intro u hu
                    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
                    exact hPU' u hu
                  · intro u hu
                    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
                    exact hPQy u hu
                  · intro u hu
                    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
                    exact hPQx u hu
                  · intro u hu
                    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
                    exact hPQz u hu
                rcases typeD_adj_xz_step G wv we U m q r hr2 hrq v hvU y x z y' x' z'
                  hy'U' hx'U' hz'U' h_yz h_xz hvy' hvz' hmv_new hmx_new hmz_new
                  Qy Qx Qz hQy hQx hQz hQyU' hQxU' hQzU'
                  (fun u h1 h2 => hQxQy u h2 h1) hQyQz hQxQz S hScard hS_rev with
                  hCyc | hCnew
                · exact Or.inl hCyc
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r + 1, hCnew⟩)))
              · -- Branch 5.5: v adj ONLY to z'
                simp only [m', if_neg hvx'] at hmx'
                simp only [m', if_neg hvy'] at hmy'
                have hmvD : 2 * (q - r) ≤ m v := le_trans hmy' (hv_max y' hy'U)
                let Qz' : G.Walk z v := Qz.concat hvz'.symm
                refine Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr2, hrq,
                  x, y, z, x', y', v, hxU, hyU, hzU, hx'U, hy'U, hvU,
                  hxy, hxz, hyz, h_xz, h_yz, hmx', hmy', hmvD,
                  Qx, Qy, Qz', hQx, hQy, hQz.concat hv_not_Qz hvz'.symm,
                  hQxU, hQyU, ?_, hQxQy, ?_, ?_, S, hScard, ?_⟩)))
                · intro u hu
                  simp only [Qz', SimpleGraph.Walk.support_concat,
                    List.mem_append, List.mem_singleton] at hu
                  rcases hu with h | rfl
                  · exact hQzU u h
                  · exact hvU
                · intro u hu1 hu2
                  simp only [Qz', SimpleGraph.Walk.support_concat,
                    List.mem_append, List.mem_singleton] at hu2
                  rcases hu2 with h | rfl
                  · exact hQxQz u hu1 h
                  · exact hv_not_Qx hu1
                · intro u hu1 hu2
                  simp only [Qz', SimpleGraph.Walk.support_concat,
                    List.mem_append, List.mem_singleton] at hu2
                  rcases hu2 with h | rfl
                  · exact hQyQz u hu1 h
                  · exact hv_not_Qy hu1
                · intro s hs
                  obtain ⟨P, hP, hPU', hPw, hPQx, hPQy, hPQz⟩ := hS s hs
                  refine ⟨P, hP, fun u hu => Finset.mem_of_mem_erase (hPU' u hu), hPw,
                    hPQx, hPQy, ?_⟩
                  intro u huP huQz'
                  simp only [Qz', SimpleGraph.Walk.support_concat,
                    List.mem_append, List.mem_singleton] at huQz'
                  rcases huQz' with h | rfl
                  · exact hPQz u huP h
                  · exact (Finset.mem_erase.mp (hPU' u huP)).1 rfl
          · -- v NOT adj to z'
            simp only [m', if_neg hvz'] at hmz'
            by_cases hvx' : G.Adj v x'
            · -- Branch 5.3: v not adj to z', v adj to x'
              have hmvD : 2 * (q - r) ≤ m v := le_trans hmz' (hv_max z' hz'U)
              have hmyD : 2 * (q - r) - 1 ≤ m y' := by
                by_cases hvy' : G.Adj v y'
                · simp only [m', if_pos hvy'] at hmy'; omega
                · simp only [m', if_neg hvy'] at hmy'; omega
              let Qx' : G.Walk x v := Qx.concat hvx'.symm
              refine Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr2, hrq,
                y, x, z, y', v, z', hyU, hxU, hzU, hy'U, hvU, hz'U,
                hxy.symm, hyz, hxz, h_yz, h_xz, hmyD, hmvD, hmz',
                Qy, Qx', Qz, hQy, hQx.concat hv_not_Qx hvx'.symm, hQz,
                hQyU, ?_, hQzU, ?_, hQyQz, ?_, S, hScard, ?_⟩)))
              · intro u hu
                simp only [Qx', SimpleGraph.Walk.support_concat,
                  List.mem_append, List.mem_singleton] at hu
                rcases hu with h | rfl
                · exact hQxU u h
                · exact hvU
              · intro u hu1 hu2
                simp only [Qx', SimpleGraph.Walk.support_concat,
                  List.mem_append, List.mem_singleton] at hu2
                rcases hu2 with h | rfl
                · exact hQxQy u h hu1
                · exact hv_not_Qy hu1
              · intro u hu1 hu2
                simp only [Qx', SimpleGraph.Walk.support_concat,
                  List.mem_append, List.mem_singleton] at hu1
                rcases hu1 with h | rfl
                · exact hQxQz u h hu2
                · exact hv_not_Qz hu2
              · intro s hs
                obtain ⟨P, hP, hPU', hPw, hPQx, hPQy, hPQz⟩ := hS s hs
                refine ⟨P.reverse, hP.reverse, ?_, by rw [pathWeight_reverse, hPw],
                  ?_, ?_, ?_⟩
                · intro u hu
                  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
                  exact Finset.mem_of_mem_erase (hPU' u hu)
                · intro u hu
                  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
                  exact hPQy u hu
                · intro u hu huQx'
                  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
                  simp only [Qx', SimpleGraph.Walk.support_concat,
                    List.mem_append, List.mem_singleton] at huQx'
                  rcases huQx' with h | rfl
                  · exact hPQx u hu h
                  · exact False.elim ((Finset.mem_erase.mp (hPU' u hu)).1 rfl)
                · intro u hu
                  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
                  exact hPQz u hu
            · simp only [m', if_neg hvx'] at hmx'
              by_cases hvy' : G.Adj v y'
              · -- Branch 5.4: v adj ONLY to y'
                have hmvD : 2 * (q - r) ≤ m v := le_trans hmz' (hv_max z' hz'U)
                let Qy' : G.Walk y v := Qy.concat hvy'.symm
                refine Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr2, hrq,
                  x, y, z, x', v, z', hxU, hyU, hzU, hx'U, hvU, hz'U,
                  hxy, hxz, hyz, h_xz, h_yz, hmx', hmvD, hmz',
                  Qx, Qy', Qz, hQx, hQy.concat hv_not_Qy hvy'.symm, hQz,
                  hQxU, ?_, hQzU, ?_, hQxQz, ?_, S, hScard, ?_⟩)))
                · intro u hu
                  simp only [Qy', SimpleGraph.Walk.support_concat,
                    List.mem_append, List.mem_singleton] at hu
                  rcases hu with h | rfl
                  · exact hQyU u h
                  · exact hvU
                · intro u hu1 hu2
                  simp only [Qy', SimpleGraph.Walk.support_concat,
                    List.mem_append, List.mem_singleton] at hu2
                  rcases hu2 with h | rfl
                  · exact hQxQy u hu1 h
                  · exact hv_not_Qx hu1
                · intro u hu1 hu2
                  simp only [Qy', SimpleGraph.Walk.support_concat,
                    List.mem_append, List.mem_singleton] at hu1
                  rcases hu1 with h | rfl
                  · exact hQyQz u h hu2
                  · exact hv_not_Qz hu2
                · intro s hs
                  obtain ⟨P, hP, hPU', hPw, hPQx, hPQy, hPQz⟩ := hS s hs
                  refine ⟨P, hP, fun u hu => Finset.mem_of_mem_erase (hPU' u hu), hPw,
                    hPQx, ?_, hPQz⟩
                  intro u huP huQy'
                  simp only [Qy', SimpleGraph.Walk.support_concat,
                    List.mem_append, List.mem_singleton] at huQy'
                  rcases huQy' with h | rfl
                  · exact hPQy u huP h
                  · exact False.elim ((Finset.mem_erase.mp (hPU' u huP)).1 rfl)
              · -- Branch 5.6: v adj to NONE of x', y', z'
                simp only [m', if_neg hvy'] at hmy'
                refine Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr2, hrq,
                  x, y, z, x', y', z', hxU, hyU, hzU, hx'U, hy'U, hz'U,
                  hxy, hxz, hyz, h_xz, h_yz, hmx', hmy', hmz',
                  Qx, Qy, Qz, hQx, hQy, hQz, hQxU, hQyU, hQzU,
                  hQxQy, hQxQz, hQyQz, S, hScard, ?_⟩)))
                intro s hs
                obtain ⟨P, hP, hPU', hPw, hPQx, hPQy, hPQz⟩ := hS s hs
                exact ⟨P, hP, fun u hu => Finset.mem_of_mem_erase (hPU' u hu), hPw,
                  hPQx, hPQy, hPQz⟩

end OMA.H1_arxiv_2407_01198

theorem OMA.solution : OMA.R_arxiv_2407_01198_R1.H1 := by
  intro A _ _ n G _ wv we hconn hcard3 hmin
  have : Nonempty (Fin n) := hconn.nonempty
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  have hdeg : ∀ u ∈ (Finset.univ : Finset (Fin n)),
      2 * Fintype.card A - 1 ≤ (Finset.univ.filter (fun w => G.Adj u w)).card + 0 := by
    intro u _
    have hfilt : Finset.univ.filter (fun w => G.Adj u w) = G.neighborFinset u := by
      rw [SimpleGraph.neighborFinset_eq_filter]
    rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, add_zero]
    have hle : G.minDegree ≤ G.degree u := G.minDegree_le_degree u
    omega
  rcases OMA.H1_arxiv_2407_01198.deficit_induction_general hcard3 G wv we n
      Finset.univ (fun _ => 0) (by simp) hne hdeg with
    hCyc | hA | hB | ⟨r, hC⟩ | ⟨r, hD⟩
  · exact hCyc
  · rcases hA with ⟨_, _, hm⟩; dsimp only at hm; omega
  · rcases hB with ⟨_, _, _, _, _, hm, _⟩; dsimp only at hm; omega
  · rcases hC with ⟨_, _, _, _, _, _, _, hm, _⟩; dsimp only at hm; omega
  · rcases hD with ⟨_, hrq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _⟩
    dsimp only at hm; omega
