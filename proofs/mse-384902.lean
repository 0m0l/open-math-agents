import OMAStatements.S_mse_384902

namespace MSE384902Aux

open Polynomial

private def degreeTwoTerms {G : Type*} [Add G] [Zero G] (a b : G) : List G :=
  [0, a, b, a + a, a + b, b + b]

theorem grp_contra {G : Type*} [CommRing G] (a b : G)
    (h1 : a ≠ 0) (h2 : b ≠ 0) (h3 : a + a ≠ 0) (h4 : a + b ≠ 0) (h5 : b + b ≠ 0)
    (h6 : a ≠ b) (h7 : a ≠ b + b) (h8 : b ≠ a + a)
    (haab : a + a + b ∈ degreeTwoTerms a b)
    (habb : a + (b + b) ∈ degreeTwoTerms a b) : False := by
  simp [degreeTwoTerms] at haab habb
  have aab : a + a + b = 0 := by
    rcases haab with h | h | h | h | h | h
    · exact h
    · exact (h4 (by linear_combination h)).elim
    · exact (h3 (by linear_combination h)).elim
    · exact (h2 (by linear_combination h)).elim
    · exact (h1 (by linear_combination h)).elim
    · exact (h8 (by linear_combination -h)).elim
  have abb : a + (b + b) = 0 := by
    rcases habb with h | h | h | h | h | h
    · exact h
    · exact (h5 (by linear_combination h)).elim
    · exact (h4 (by linear_combination h)).elim
    · exact (h7 (by linear_combination -h)).elim
    · exact (h2 (by linear_combination h)).elim
    · exact (h1 (by linear_combination h)).elim
  exact h6 (by linear_combination aab - abb)

theorem comb (F D : Finset ℕ) (hcard : F.card ≤ 6) (h0 : 0 ∈ F)
    (htriple : ∀ e ∈ F, ∀ f ∈ F, ∀ g ∈ F, 0 < e → 0 < f → 0 < g → e + f + g ∉ F)
    (hD : D ⊆ F) (hD3 : 3 ≤ D.card)
    (hDsum : ∀ d ∈ D, ∃ e ∈ F, ∃ f ∈ F, 0 < e ∧ 0 < f ∧ d = e + f) :
    ∃ a b, a ∈ F ∧ b ∈ F ∧ a + a ∈ F ∧ a + b ∈ F ∧ b + b ∈ F ∧
      (∀ x ∈ F, x = 0 ∨ x = a ∨ x = b ∨ x = a + a ∨ x = a + b ∨ x = b + b) ∧
      0 < a ∧ 0 < b ∧ a ≠ b ∧ a ≠ b + b ∧ b ≠ a + a := by
  classical
  set P := F.filter (fun e => 0 < e) with hP
  set G := P.filter (fun e => ∀ x ∈ P, ∀ y ∈ P, e ≠ x + y) with hG
  have memP : ∀ e, e ∈ P ↔ e ∈ F ∧ 0 < e := fun e => by simp [hP]
  have memG : ∀ e, e ∈ G ↔ e ∈ P ∧ ∀ x ∈ P, ∀ y ∈ P, e ≠ x + y := fun e => by simp [hG]
  have gD : ∀ d ∈ D, ∃ e ∈ G, ∃ f ∈ G, d = e + f := by
    intro d hd
    obtain ⟨e, he, f, hf, he0, hf0, rfl⟩ := hDsum d hd
    have hdF : e + f ∈ F := hD hd
    refine ⟨e, ?_, f, ?_, rfl⟩
    · refine (memG e).2 ⟨(memP e).2 ⟨he, he0⟩, ?_⟩
      intro x hx y hy hxy
      rw [memP] at hx hy
      exact htriple x hx.1 y hy.1 f hf hx.2 hy.2 hf0 (by rw [← hxy]; exact hdF)
    · refine (memG f).2 ⟨(memP f).2 ⟨hf, hf0⟩, ?_⟩
      intro x hx y hy hxy
      rw [memP] at hx hy
      exact htriple e he x hx.1 y hy.1 he0 hx.2 hy.2 (by rw [add_assoc, ← hxy]; exact hdF)
  have GP : ∀ e ∈ G, e ∈ P := fun e he => ((memG e).1 he).1
  have Gpos : ∀ e ∈ G, 0 < e := fun e he => ((memP e).1 (GP e he)).2
  have GF : ∀ e ∈ G, e ∈ F := fun e he => ((memP e).1 (GP e he)).1
  have hdisj : Disjoint G D := by
    rw [Finset.disjoint_left]
    intro g hg hgD
    obtain ⟨e, he, f, hf, rfl⟩ := gD g hgD
    exact ((memG _).1 hg).2 e (GP e he) f (GP f hf) rfl
  have h0GD : (0 : ℕ) ∉ G ∪ D := by
    rw [Finset.mem_union]
    rintro (h | h)
    · exact absurd (Gpos 0 h) (lt_irrefl 0)
    · obtain ⟨e, he, f, hf, hef⟩ := gD 0 h
      have := Gpos e he
      omega
  have hsub : insert 0 (G ∪ D) ⊆ F := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | h | h
    · exact h0
    · exact GF x h
    · exact hD h
  have hcardU : (insert 0 (G ∪ D)).card = G.card + D.card + 1 := by
    rw [Finset.card_insert_of_notMem h0GD, Finset.card_union_of_disjoint hdisj]
  have hle := Finset.card_le_card hsub
  have hG2 : G.card ≤ 2 := by omega
  have hG2' : G.card = 2 := by
    by_contra hne
    have hG1 : G.card ≤ 1 := by omega
    rw [Finset.card_le_one] at hG1
    have hD1 : D.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro d1 hd1 d2 hd2
      obtain ⟨e1, he1, f1, hf1, rfl⟩ := gD d1 hd1
      obtain ⟨e2, he2, f2, hf2, rfl⟩ := gD d2 hd2
      rw [hG1 e1 he1 e2 he2, hG1 f1 hf1 f2 hf2]
    omega
  obtain ⟨a, b, hab, hGab⟩ := Finset.card_eq_two.1 hG2'
  have haG : a ∈ G := by rw [hGab]; simp
  have hbG : b ∈ G := by rw [hGab]; simp
  have hDsub : D ⊆ {a + a, a + b, b + b} := by
    intro d hd
    obtain ⟨e, he, f, hf, rfl⟩ := gD d hd
    rw [hGab, Finset.mem_insert, Finset.mem_singleton] at he hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> simp [add_comm]
  have hDeq : D = {a + a, a + b, b + b} :=
    Finset.eq_of_subset_of_card_le hDsub (le_trans Finset.card_le_three hD3)
  have hFeq : insert 0 (G ∪ D) = F := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hDmem : a + a ∈ D ∧ a + b ∈ D ∧ b + b ∈ D := by rw [hDeq]; simp
  refine ⟨a, b, GF a haG, GF b hbG, hD hDmem.1, hD hDmem.2.1, hD hDmem.2.2, ?_, Gpos a haG,
    Gpos b hbG, hab, ?_, ?_⟩
  · intro x hx
    rw [← hFeq, Finset.mem_insert, Finset.mem_union, hGab, hDeq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    tauto
  · exact ((memG a).1 haG).2 b (GP b hbG) b (GP b hbG)
  · exact ((memG b).1 hbG).2 a (GP a haG) a (GP a haG)

theorem mulE (E : Set ℕ) (E0 : 0 ∈ E) (Eadd : ∀ x ∈ E, ∀ y ∈ E, x + y ∈ E) :
    ∀ n, ∀ x ∈ E, n * x ∈ E := by
  intro n
  induction n with
  | zero => intro x _; simpa using E0
  | succ n ih => intro x hx; rw [Nat.succ_mul]; exact Eadd _ (ih x hx) x hx

theorem apery_rep (E : Set ℕ) (N : ℕ) (hN : 0 < N) :
    ∀ e ∈ E, ∃ z, (z ∈ E ∧ ¬(N ≤ z ∧ z - N ∈ E)) ∧ ∃ j, e = z + N * j := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro he
    by_cases h : N ≤ e ∧ e - N ∈ E
    · obtain ⟨z, hz, j, hj⟩ := ih (e - N) (by omega) h.2
      exact ⟨z, hz, j + 1, by rw [Nat.mul_succ]; omega⟩
    · exact ⟨e, ⟨he, h⟩, 0, by simp⟩

theorem Vmul_abs {k Q : Type*} [Field k] [CommRing Q] [Algebra k Q] (E : Set ℕ) (N : ℕ)
    (Eadd : ∀ x ∈ E, ∀ y ∈ E, x + y ∈ E) (T : ℕ → Q)
    (hmul : ∀ e ∈ E, ∀ f ∈ E, T e * T f = T (e + f))
    (hzero : ∀ e ∈ E, N ≤ e → e - N ∈ E → T e = 0) :
    (∀ e ∈ E, T e ∈ Submodule.span k (T '' {e | e ∈ E ∧ ¬(N ≤ e ∧ e - N ∈ E)})) ∧
    (∀ a ∈ Submodule.span k (T '' {e | e ∈ E ∧ ¬(N ≤ e ∧ e - N ∈ E)}),
      ∀ b ∈ Submodule.span k (T '' {e | e ∈ E ∧ ¬(N ≤ e ∧ e - N ∈ E)}),
      a * b ∈ Submodule.span k (T '' {e | e ∈ E ∧ ¬(N ≤ e ∧ e - N ∈ E)})) := by
  set V := Submodule.span k (T '' {e | e ∈ E ∧ ¬(N ≤ e ∧ e - N ∈ E)}) with hV
  have TinV : ∀ e ∈ E, T e ∈ V := by
    intro e he
    by_cases h : N ≤ e ∧ e - N ∈ E
    · rw [hzero e he h.1 h.2]; exact V.zero_mem
    · exact Submodule.subset_span ⟨e, ⟨he, h⟩, rfl⟩
  refine ⟨TinV, ?_⟩
  have hVV : V * V ≤ V := by
    rw [hV, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨e, he, rfl⟩, _, ⟨f, hf, rfl⟩, rfl⟩
    show T e * T f ∈ (V : Set Q)
    rw [hmul e he.1 f hf.1]
    exact TinV _ (Eadd e he.1 f hf.1)
  exact fun a ha b hb => hVV (Submodule.mul_mem_mul ha hb)

def IndHyp (k Q : Type*) [Field k] [CommRing Q] [Algebra k Q] (E : Set ℕ) (N : ℕ)
    (T : ℕ → Q) : Prop :=
  ∀ (s : Finset {e | e ∈ E ∧ ¬(N ≤ e ∧ e - N ∈ E)}) (g : {e | e ∈ E ∧ ¬(N ≤ e ∧ e - N ∈ E)} → k),
    ∑ i ∈ s, algebraMap k Q (g i) * T i = 0 → ∀ i ∈ s, g i = 0

theorem core {k Q : Type*} [Field k] [CommRing Q] [Algebra k Q] [FiniteDimensional k Q]
    (E : Set ℕ) (N : ℕ) (E0 : 0 ∈ E) (Eadd : ∀ x ∈ E, ∀ y ∈ E, x + y ∈ E) (EN : N ∈ E)
    (T : ℕ → Q) (hone : T 0 = 1) (hmul : ∀ e ∈ E, ∀ f ∈ E, T e * T f = T (e + f))
    (hzero : ∀ e ∈ E, N ≤ e → e - N ∈ E → T e = 0)
    (hadj : ∀ q : Q, q ∈ Algebra.adjoin k (T '' E))
    (hind0 : IndHyp k Q E N T)
    (hdim : Module.finrank k Q ≤ 6)
    (h3 : ∀ u v w : Q, IsNilpotent u → IsNilpotent v → IsNilpotent w → u * v * w = 0)
    (h4 : ∃ u v : Q, IsNilpotent u ∧ IsNilpotent v ∧
      LinearIndependent k ![u * u, u * v, v * v]) : False := by
  classical
  have hind : LinearIndependent k (fun e : {e | e ∈ E ∧ ¬(N ≤ e ∧ e - N ∈ E)} => T e) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    refine hind0 s g ?_ i hi
    simpa only [Algebra.smul_def] using hsum
  have hspan : ∀ q : Q, q ∈ Submodule.span k (T '' {e | e ∈ E ∧ ¬(N ≤ e ∧ e - N ∈ E)}) := by
    obtain ⟨TinV, Vmul⟩ := Vmul_abs (k := k) E N Eadd T hmul hzero
    intro q
    have hq := hadj q
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨e, he, rfl⟩ := hx
      exact TinV e he
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one, ← hone]
      exact Submodule.smul_mem _ c (TinV 0 E0)
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Vmul x hx y hy
  set Ap : Set ℕ := {e | e ∈ E ∧ ¬(N ≤ e ∧ e - N ∈ E)} with hAp
  obtain ⟨u, v, hu, hv, hli⟩ := h4
  have hnt : Nontrivial Q := by
    have := hli.ne_zero 0
    exact nontrivial_of_ne _ _ this
  have hfin : Ap.Finite := Set.finite_coe_iff.mp hind.finite
  set F := hfin.toFinset with hF
  have memF : ∀ e, e ∈ F ↔ e ∈ E ∧ ¬(N ≤ e ∧ e - N ∈ E) := fun e => by
    rw [hF, Set.Finite.mem_toFinset]; exact Iff.rfl
  have hFcard : F.card ≤ 6 := by
    have hli2 : LinearIndependent k (fun e : F => T e) := by
      have := hind.comp (fun e : F => (⟨e.1, (memF e.1).1 e.2⟩ : Ap))
        (by intro x y hxy; simp only [Subtype.mk.injEq] at hxy; exact Subtype.ext hxy)
      exact this
    have := hli2.fintype_card_le_finrank
    rw [Fintype.card_coe] at this
    omega
  have Tne : ∀ e ∈ F, T e ≠ 0 := fun e he => hind.ne_zero ⟨e, (memF e).1 he⟩
  have Tpow : ∀ e ∈ E, ∀ n, T e ^ n = T (n * e) := by
    intro e he n
    induction n with
    | zero => simp [hone]
    | succ n ih =>
      rw [pow_succ, ih, hmul _ (mulE E E0 Eadd n e he) e he, Nat.succ_mul]
  have Tnil : ∀ e ∈ F, 0 < e → IsNilpotent (T e) := by
    intro e he hpos
    have he' := (memF e).1 he
    have hNpos : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · exfalso; apply he'.2; rw [h]; exact ⟨Nat.zero_le _, by simpa using he'.1⟩
      · exact h
    refine ⟨N, ?_⟩
    rw [Tpow e he'.1 N]
    apply hzero _ (mulE E E0 Eadd N e he'.1) (Nat.le_mul_of_pos_right N hpos)
    have : N * e - N = (e - 1) * N := by
      rw [Nat.mul_comm (e - 1) N, Nat.mul_sub_one]
    rw [this]
    exact mulE E E0 Eadd _ N EN
  have htriple : ∀ e ∈ F, ∀ f ∈ F, ∀ g ∈ F, 0 < e → 0 < f → 0 < g → e + f + g ∉ F := by
    intro e he f hf g hg he0 hf0 hg0 hsum
    have hz := h3 _ _ _ (Tnil e he he0) (Tnil f hf hf0) (Tnil g hg hg0)
    have heE := ((memF e).1 he).1
    have hfE := ((memF f).1 hf).1
    have hgE := ((memF g).1 hg).1
    rw [hmul e heE f hfE, hmul _ (Eadd e heE f hfE) g hgE] at hz
    exact Tne _ hsum hz
  set D := F.filter (fun d => ∃ e ∈ F, ∃ f ∈ F, 0 < e ∧ 0 < f ∧ d = e + f) with hD
  set M : Submodule k Q := Submodule.span k (T '' {e | e ∈ F ∧ 0 < e}) with hM
  set W : Submodule k Q := Submodule.span k ((D.image T : Finset Q) : Set Q) with hW
  have nilM : ∀ m ∈ M, IsNilpotent m := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, ⟨he, hpos⟩, rfl⟩ := hx
      exact Tnil e he hpos
    | zero => exact IsNilpotent.zero
    | add x y _ _ hx hy => exact (Commute.all x y).isNilpotent_add hx hy
    | smul c x _ hx => exact hx.smul c
  have nilInM : ∀ q : Q, IsNilpotent q → q ∈ M := by
    intro q hq
    have hle : Submodule.span k (T '' Ap) ≤ Submodule.span k {(1 : Q)} ⊔ M := by
      rw [Submodule.span_le]
      rintro _ ⟨e, he, rfl⟩
      rcases Nat.eq_zero_or_pos e with h0 | hpos
      · subst h0
        rw [hone]
        exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1)
      · refine Submodule.mem_sup_right (Submodule.subset_span ⟨e, ⟨?_, hpos⟩, rfl⟩)
        exact (memF e).2 he
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hle (hspan q))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    by_cases hc : c = 0
    · rw [hc, zero_smul, zero_add] at hyz
      rw [← hyz]; exact hz
    · exfalso
      have hnil : IsNilpotent (c • (1 : Q)) := by
        have : c • (1 : Q) = q - z := by rw [← hyz]; ring
        rw [this]
        exact (Commute.all q z).isNilpotent_sub hq (nilM z hz)
      obtain ⟨n, hn⟩ := hnil
      rw [_root_.smul_pow, one_pow] at hn
      rcases smul_eq_zero.1 hn with h | h
      · exact pow_ne_zero n hc h
      · exact one_ne_zero h
  have MMW : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ W := by
    intro x hx y hy
    have hMM : M * M ≤ W := by
      rw [hM, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨e, ⟨he, hepos⟩, rfl⟩, _, ⟨f, ⟨hf, hfpos⟩, rfl⟩, rfl⟩
      have heE := ((memF e).1 he).1
      have hfE := ((memF f).1 hf).1
      show T e * T f ∈ (W : Set Q)
      rw [hmul e heE f hfE]
      by_cases hs : e + f ∈ F
      · apply Submodule.subset_span
        rw [Finset.coe_image]
        refine ⟨e + f, ?_, rfl⟩
        rw [Finset.mem_coe, hD, Finset.mem_filter]
        exact ⟨hs, e, he, f, hf, hepos, hfpos, rfl⟩
      · have hs' : N ≤ e + f ∧ e + f - N ∈ E := by
          by_contra hc
          exact hs ((memF _).2 ⟨Eadd e heE f hfE, hc⟩)
        rw [hzero _ (Eadd e heE f hfE) hs'.1 hs'.2]
        exact W.zero_mem
    exact hMM (Submodule.mul_mem_mul hx hy)
  have huM := nilInM u hu
  have hvM := nilInM v hv
  have hmemW : ∀ i, ![u * u, u * v, v * v] i ∈ W := by
    intro i
    fin_cases i
    · exact MMW u huM u huM
    · exact MMW u huM v hvM
    · exact MMW v hvM v hvM
  have hliW : LinearIndependent k (fun i => (⟨![u * u, u * v, v * v] i, hmemW i⟩ : W)) :=
    LinearIndependent.of_comp W.subtype hli
  have h3W := hliW.fintype_card_le_finrank
  have hWD : Module.finrank k W ≤ D.card :=
    le_trans (finrank_span_finset_le_card (D.image T)) Finset.card_image_le
  simp only [Fintype.card_fin] at h3W
  have hD3 : 3 ≤ D.card := le_trans h3W hWD
  have hDF : D ⊆ F := Finset.filter_subset _ _
  have hNpos : 0 < N := by
    obtain ⟨d, hd⟩ : D.Nonempty := Finset.card_pos.1 (by omega)
    have hd' := (memF d).1 (hDF hd)
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso; apply hd'.2; rw [h]; exact ⟨Nat.zero_le _, by simpa using hd'.1⟩
    · exact h
  have h0F : 0 ∈ F := (memF 0).2 ⟨E0, by omega⟩
  have hDsum : ∀ d ∈ D, ∃ e ∈ F, ∃ f ∈ F, 0 < e ∧ 0 < f ∧ d = e + f := by
    intro d hd
    rw [hD, Finset.mem_filter] at hd
    exact hd.2
  obtain ⟨a, b, ha, hb, haa, hab, hbb, hall, ha0, hb0, hab', habb, hbaa⟩ :=
    comb F D hFcard h0F htriple hDF hD3 hDsum
  have res_inj : ∀ x ∈ F, ∀ y ∈ F, ((x : ℕ) : ZMod N) = (y : ZMod N) → x = y := by
    have key : ∀ x ∈ F, ∀ y ∈ F, x ≤ y → x % N = y % N → x = y := by
      intro x hx y hy hxy hmod
      have hxE := ((memF x).1 hx).1
      have hy' := (memF y).1 hy
      obtain ⟨j, hj⟩ : N ∣ y - x := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm)
      cases j with
      | zero => simp at hj; omega
      | succ j =>
        rw [Nat.mul_succ] at hj
        have hc : N * j ∈ E := by rw [Nat.mul_comm]; exact mulE E E0 Eadd j N EN
        generalize N * j = c at hj hc
        exfalso
        apply hy'.2
        refine ⟨by omega, ?_⟩
        have : y - N = x + c := by omega
        rw [this]
        exact Eadd x hxE c hc
    intro x hx y hy hxy
    rw [ZMod.natCast_eq_natCast_iff'] at hxy
    rcases le_total x y with h | h
    · exact key x hx y hy h hxy
    · exact (key y hy x hx h hxy.symm).symm
  have clos : ∀ x ∈ F, ∀ y ∈ F, ∃ z ∈ F, ((x + y : ℕ) : ZMod N) = (z : ZMod N) := by
    intro x hx y hy
    obtain ⟨z, hz, j, hj⟩ := apery_rep E N hNpos (x + y)
      (Eadd x ((memF x).1 hx).1 y ((memF y).1 hy).1)
    refine ⟨z, (memF z).2 hz, ?_⟩
    rw [hj]
    push_cast [ZMod.natCast_self]
    ring
  have ne : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ((x : ℕ) : ZMod N) ≠ (y : ZMod N) :=
    fun x hx y hy hxy h => hxy (res_inj x hx y hy h)
  have six : ∀ x ∈ F, ∀ y ∈ F, ∀ s : ZMod N, s = ((x + y : ℕ) : ZMod N) →
      s ∈ degreeTwoTerms (a : ZMod N) (b : ZMod N) := by
    intro x hx y hy s hs
    obtain ⟨z, hz, hz'⟩ := clos x hx y hy
    rw [hs.trans hz']
    rcases hall z hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [degreeTwoTerms, Nat.cast_add]
  apply grp_contra (a : ZMod N) (b : ZMod N)
  · simpa using ne a ha 0 h0F (by omega)
  · simpa using ne b hb 0 h0F (by omega)
  · simpa using ne (a + a) haa 0 h0F (by omega)
  · simpa using ne (a + b) hab 0 h0F (by omega)
  · simpa using ne (b + b) hbb 0 h0F (by omega)
  · exact ne a ha b hb hab'
  · simpa using ne a ha (b + b) hbb habb
  · simpa using ne b hb (a + a) haa hbaa
  · exact six (a + a) haa b hb _ (by push_cast; ring)
  · exact six a ha (b + b) hbb _ (by push_cast; ring)

theorem support_mem {k : Type} [Field k] {S : Set ℕ} (p : k[X])
    (hp : p ∈ OMA.S_mse_384902.monomialSubalgebra k S) :
    ∀ n, p.coeff n ≠ 0 → n ∈ AddSubmonoid.closure S := by
  unfold OMA.S_mse_384902.monomialSubalgebra at hp
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    intro n hn
    rw [coeff_X_pow] at hn
    split_ifs at hn with h
    · subst h; exact AddSubmonoid.subset_closure hs
    · exact absurd rfl hn
  | algebraMap r =>
    intro n hn
    rw [Polynomial.algebraMap_eq, coeff_C] at hn
    split_ifs at hn with h
    · subst h; exact zero_mem _
    · exact absurd rfl hn
  | add x y _ _ hx hy =>
    intro n hn
    rw [coeff_add] at hn
    by_cases h : x.coeff n = 0
    · rw [h, zero_add] at hn; exact hy n hn
    · exact hx n h
  | mul x y _ _ hx hy =>
    intro n hn
    rw [coeff_mul] at hn
    obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have hij : i + j = n := by simpa using hij
    have hi : x.coeff i ≠ 0 := left_ne_zero_of_mul hne
    have hj : y.coeff j ≠ 0 := right_ne_zero_of_mul hne
    rw [← hij]
    exact add_mem (hx i hi) (hy j hj)

theorem X_pow_mem {k : Type} [Field k] {S : Set ℕ} {e : ℕ}
    (he : e ∈ AddSubmonoid.closure S) : (X : k[X]) ^ e ∈ OMA.S_mse_384902.monomialSubalgebra k S := by
  induction he using AddSubmonoid.closure_induction with
  | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
  | zero => rw [pow_zero]; exact Subalgebra.one_mem _
  | add x y _ _ hx hy => rw [pow_add]; exact Subalgebra.mul_mem _ hx hy

theorem ideal_coeff {k : Type} [Field k] {S : Set ℕ} {N : ℕ}
    (hN : (X : k[X]) ^ N ∈ OMA.S_mse_384902.monomialSubalgebra k S) (r : OMA.S_mse_384902.monomialSubalgebra k S)
    (hr : r ∈ Ideal.span {(⟨(X : k[X]) ^ N, hN⟩ : OMA.S_mse_384902.monomialSubalgebra k S)}) (n : ℕ)
    (hn : (r : k[X]).coeff n ≠ 0) : N ≤ n ∧ n - N ∈ AddSubmonoid.closure S := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  have h1 : ((a * ⟨(X : k[X]) ^ N, hN⟩ : OMA.S_mse_384902.monomialSubalgebra k S) : k[X]) =
      (a : k[X]) * X ^ N := rfl
  rw [h1, coeff_mul_X_pow'] at hn
  split_ifs at hn with h
  · exact ⟨h, support_mem _ a.2 _ hn⟩
  · exact absurd rfl hn

noncomputable abbrev Qt (k : Type) [Field k] (S : Set ℕ) (N : ℕ)
    (hN : (X : k[X]) ^ N ∈ OMA.S_mse_384902.monomialSubalgebra k S) : Type :=
  OMA.S_mse_384902.monomialSubalgebra k S ⧸ Ideal.span {(⟨(X : k[X]) ^ N, hN⟩ : OMA.S_mse_384902.monomialSubalgebra k S)}

open Classical in
noncomputable def Tq (k : Type) [Field k] (S : Set ℕ) (N : ℕ)
    (hN : (X : k[X]) ^ N ∈ OMA.S_mse_384902.monomialSubalgebra k S) (e : ℕ) : Qt k S N hN :=
  if h : e ∈ AddSubmonoid.closure S then Ideal.Quotient.mk _ ⟨(X : k[X]) ^ e, X_pow_mem h⟩
  else 0

theorem Tq_def {k : Type} [Field k] {S : Set ℕ} {N : ℕ}
    (hN : (X : k[X]) ^ N ∈ OMA.S_mse_384902.monomialSubalgebra k S) (e : ℕ) (he : e ∈ AddSubmonoid.closure S) :
    Tq k S N hN e = Ideal.Quotient.mk _ ⟨(X : k[X]) ^ e, X_pow_mem he⟩ := by
  unfold Tq; rw [dif_pos he]

theorem Tq_one {k : Type} [Field k] {S : Set ℕ} {N : ℕ}
    (hN : (X : k[X]) ^ N ∈ OMA.S_mse_384902.monomialSubalgebra k S) : Tq k S N hN 0 = 1 := by
  rw [Tq_def hN 0 (zero_mem _)]
  have h1 : (⟨(X : k[X]) ^ 0, X_pow_mem (zero_mem _)⟩ : OMA.S_mse_384902.monomialSubalgebra k S) = 1 :=
    Subtype.ext (by simp)
  rw [h1, map_one]

theorem Tq_mul {k : Type} [Field k] {S : Set ℕ} {N : ℕ}
    (hN : (X : k[X]) ^ N ∈ OMA.S_mse_384902.monomialSubalgebra k S) :
    ∀ e ∈ (AddSubmonoid.closure S : Set ℕ), ∀ f ∈ (AddSubmonoid.closure S : Set ℕ),
      Tq k S N hN e * Tq k S N hN f = Tq k S N hN (e + f) := by
  intro e he f hf
  rw [Tq_def hN e he, Tq_def hN f hf, Tq_def hN (e + f) (add_mem he hf), ← map_mul]
  congr 1
  apply Subtype.ext
  show (X : k[X]) ^ e * X ^ f = X ^ (e + f)
  rw [pow_add]

theorem Tq_zero {k : Type} [Field k] {S : Set ℕ} {N : ℕ}
    (hN : (X : k[X]) ^ N ∈ OMA.S_mse_384902.monomialSubalgebra k S) :
    ∀ e ∈ (AddSubmonoid.closure S : Set ℕ), N ≤ e →
      e - N ∈ (AddSubmonoid.closure S : Set ℕ) → Tq k S N hN e = 0 := by
  intro e he h1 h2
  rw [Tq_def hN e he, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  refine ⟨⟨(X : k[X]) ^ (e - N), X_pow_mem h2⟩, Subtype.ext ?_⟩
  show (X : k[X]) ^ (e - N) * X ^ N = X ^ e
  rw [← pow_add, Nat.sub_add_cancel h1]

theorem Tq_adj {k : Type} [Field k] {S : Set ℕ} {N : ℕ}
    (hN : (X : k[X]) ^ N ∈ OMA.S_mse_384902.monomialSubalgebra k S) :
    ∀ q : Qt k S N hN, q ∈ Algebra.adjoin k (Tq k S N hN '' (AddSubmonoid.closure S : Set ℕ)) := by
  have key : ∀ p, p ∈ Algebra.adjoin k ((fun s : ℕ => (X : k[X]) ^ s) '' S) →
      ∀ hp : p ∈ OMA.S_mse_384902.monomialSubalgebra k S,
      Ideal.Quotient.mk (Ideal.span {(⟨(X : k[X]) ^ N, hN⟩ : OMA.S_mse_384902.monomialSubalgebra k S)})
        (⟨p, hp⟩ : OMA.S_mse_384902.monomialSubalgebra k S) ∈
        Algebra.adjoin k (Tq k S N hN '' (AddSubmonoid.closure S : Set ℕ)) := by
    intro p hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      intro hp'
      have h : Tq k S N hN s ∈ Algebra.adjoin k (Tq k S N hN '' (AddSubmonoid.closure S : Set ℕ)) :=
        Algebra.subset_adjoin ⟨s, AddSubmonoid.subset_closure hs, rfl⟩
      rw [Tq_def hN s (AddSubmonoid.subset_closure hs)] at h
      exact h
    | algebraMap c =>
      intro hp'
      rw [Subalgebra.mk_algebraMap, Ideal.Quotient.mk_algebraMap]
      exact Subalgebra.algebraMap_mem _ c
    | add x y hx hy ihx ihy =>
      intro hp'
      have e : (⟨x + y, hp'⟩ : OMA.S_mse_384902.monomialSubalgebra k S) = ⟨x, hx⟩ + ⟨y, hy⟩ := Subtype.ext rfl
      rw [e, map_add]
      exact Subalgebra.add_mem _ (ihx hx) (ihy hy)
    | mul x y hx hy ihx ihy =>
      intro hp'
      have e : (⟨x * y, hp'⟩ : OMA.S_mse_384902.monomialSubalgebra k S) = ⟨x, hx⟩ * ⟨y, hy⟩ := Subtype.ext rfl
      rw [e, map_mul]
      exact Subalgebra.mul_mem _ (ihx hx) (ihy hy)
  intro q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact key r.1 r.2 r.2

theorem Tq_ind {k : Type} [Field k] {S : Set ℕ} {N : ℕ}
    (hN : (X : k[X]) ^ N ∈ OMA.S_mse_384902.monomialSubalgebra k S) :
    ∀ (s : Finset {e | e ∈ (AddSubmonoid.closure S : Set ℕ) ∧
        ¬(N ≤ e ∧ e - N ∈ (AddSubmonoid.closure S : Set ℕ))})
      (g : {e | e ∈ (AddSubmonoid.closure S : Set ℕ) ∧
        ¬(N ≤ e ∧ e - N ∈ (AddSubmonoid.closure S : Set ℕ))} → k),
      ∑ i ∈ s, algebraMap k (Qt k S N hN) (g i) * Tq k S N hN i = 0 → ∀ i ∈ s, g i = 0 := by
  classical
  intro s g hsum i hi
  let polynomial : OMA.S_mse_384902.monomialSubalgebra k S :=
    ∑ e ∈ s, algebraMap k _ (g e) * ⟨(X : k[X]) ^ (e : ℕ), X_pow_mem e.2.1⟩
  have hz : Ideal.Quotient.mk (Ideal.span {(⟨(X : k[X]) ^ N, hN⟩ :
      OMA.S_mse_384902.monomialSubalgebra k S)}) polynomial = 0 := by
    refine Eq.trans ?_ hsum
    dsimp [polynomial]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [map_mul, Ideal.Quotient.mk_algebraMap, Tq_def hN e e.2.1]
  rw [Ideal.Quotient.eq_zero_iff_mem] at hz
  have hc : (polynomial : k[X]).coeff (i : ℕ) = g i := by
    dsimp [polynomial]
    rw [AddSubmonoidClass.coe_finsetSum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · simp [Polynomial.algebraMap_eq, coeff_C_mul, coeff_X_pow]
    · intro b _ hb
      have hb' : (i : ℕ) ≠ (b : ℕ) := fun h => hb (Subtype.ext h).symm
      simp [Polynomial.algebraMap_eq, coeff_C_mul, coeff_X_pow, hb']
    · intro h; exact absurd hi h
  by_contra hgi
  have h := ideal_coeff hN _ hz (i : ℕ) (by rw [hc]; exact hgi)
  exact i.2.2 h

theorem not_monomial_of {k : Type} [Field k] (A : Type) [CommRing A] [Algebra k A]
    [FiniteDimensional k A] (hdim : Module.finrank k A ≤ 6)
    (h3 : ∀ u v w : A, IsNilpotent u → IsNilpotent v → IsNilpotent w → u * v * w = 0)
    (h4 : ∃ u v : A, IsNilpotent u ∧ IsNilpotent v ∧
      LinearIndependent k ![u * u, u * v, v * v]) :
    ¬ OMA.S_mse_384902.IsMonomialForm k A := by
  rintro ⟨S, N, hN, ⟨φ⟩⟩
  have EN : N ∈ AddSubmonoid.closure S := support_mem _ hN N (by simp)
  refine core (k := k) (Q := A) (AddSubmonoid.closure S : Set ℕ) N (zero_mem _)
    (fun x hx y hy => add_mem hx hy) EN (fun e => φ.symm (Tq k S N hN e)) ?_ ?_ ?_ ?_ ?_
    hdim h3 h4
  · rw [Tq_one hN, map_one]
  · intro e he f hf
    rw [← map_mul, Tq_mul hN e he f hf]
  · intro e he h1 h2
    rw [Tq_zero hN e he h1 h2, map_zero]
  · intro a
    have h := Tq_adj hN (φ a)
    have h2 : φ.symm.toAlgHom (φ a) ∈
        (Algebra.adjoin k (Tq k S N hN '' (AddSubmonoid.closure S : Set ℕ))).map
        φ.symm.toAlgHom := Subalgebra.mem_map.2 ⟨φ a, h, rfl⟩
    rw [AlgHom.map_adjoin, Set.image_image] at h2
    have h3 : φ.symm.toAlgHom (φ a) = a := φ.symm_apply_apply a
    rw [h3] at h2
    exact h2
  · intro s g hsum i hi
    refine Tq_ind hN s g ?_ i hi
    have h := congrArg φ hsum
    rw [map_sum, map_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [map_mul, AlgEquiv.commutes, AlgEquiv.apply_symm_apply]

end MSE384902Aux

namespace MSE384902Aux

open MvPolynomial

noncomputable abbrev Jd (k : Type) [Field k] : Ideal (MvPolynomial (Fin 2) k) :=
  idealOfVars (Fin 2) k ^ 3

noncomputable abbrev Aw (k : Type) [Field k] : Type := MvPolynomial (Fin 2) k ⧸ Jd k

theorem triple_mem {R : Type*} [CommRing R] (I : Ideal R) {a b c : R} (ha : a ∈ I) (hb : b ∈ I)
    (hc : c ∈ I) : a * b * c ∈ I ^ 3 := by
  rw [pow_three']
  exact Ideal.mul_mem_mul (Ideal.mul_mem_mul ha hb) hc

theorem X_memI (k : Type) [Field k] (i : Fin 2) :
    (X i : MvPolynomial (Fin 2) k) ∈ idealOfVars (Fin 2) k :=
  Ideal.subset_span ⟨i, rfl⟩

theorem const_memI {k : Type} [Field k] (p : MvPolynomial (Fin 2) k) (hp : constantCoeff p = 0) :
    p ∈ idealOfVars (Fin 2) k := by
  have h := (mem_pow_idealOfVars_iff 1 p).2 ?_
  · simpa using h
  intro m hm
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [Finsupp.degree_eq_zero_iff] at h0
  subst h0
  rw [mem_support_iff] at hm
  apply hm
  rw [← hp, constantCoeff_eq]

theorem cc_J {k : Type} [Field k] : ∀ a ∈ Jd k, constantCoeff a = 0 := by
  intro a ha
  rw [mem_pow_idealOfVars_iff] at ha
  rw [constantCoeff_eq]
  by_contra h
  have := ha 0 (mem_support_iff.2 h)
  simp at this

noncomputable def epsA (k : Type) [Field k] : Aw k →+* k :=
  Ideal.Quotient.lift (Jd k) constantCoeff cc_J

theorem epsA_mk {k : Type} [Field k] (p : MvPolynomial (Fin 2) k) :
    epsA k (Ideal.Quotient.mk (Jd k) p) = constantCoeff p := by
  unfold epsA
  rw [Ideal.Quotient.lift_mk]

theorem nil_cc {k : Type} [Field k] (p : MvPolynomial (Fin 2) k)
    (h : IsNilpotent (Ideal.Quotient.mk (Jd k) p)) : constantCoeff p = 0 := by
  have h2 := h.map (epsA k)
  rw [epsA_mk] at h2
  exact h2.eq_zero

theorem cube_zero {k : Type} [Field k] (p : MvPolynomial (Fin 2) k) (hp : constantCoeff p = 0) :
    Ideal.Quotient.mk (Jd k) p ^ 3 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, pow_three']
  have h := const_memI p hp
  exact triple_mem _ h h h

theorem unit_of {k : Type} [Field k] (p : MvPolynomial (Fin 2) k) (hp : constantCoeff p ≠ 0) :
    IsUnit (Ideal.Quotient.mk (Jd k) p) := by
  set c := constantCoeff p with hc
  have h1 : Ideal.Quotient.mk (Jd k) p = algebraMap k (Aw k) c +
      Ideal.Quotient.mk (Jd k) (p - C c) := by
    rw [map_sub, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
    ring
  rw [h1]
  refine IsNilpotent.isUnit_add_left_of_commute ⟨3, cube_zero _ ?_⟩
    ((IsUnit.mk0 c hp).map (algebraMap k (Aw k))) (Commute.all _ _)
  rw [map_sub, constantCoeff_C, ← hc, sub_self]

theorem tri_zero (k : Type) [Field k] (i j l : Fin 2) :
    Ideal.Quotient.mk (Jd k) (X i) * Ideal.Quotient.mk (Jd k) (X j) *
      Ideal.Quotient.mk (Jd k) (X l) = 0 := by
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact triple_mem _ (X_memI k i) (X_memI k j) (X_memI k l)

noncomputable abbrev xA (k : Type) [Field k] : Aw k := Ideal.Quotient.mk (Jd k) (X 0)
noncomputable abbrev yA (k : Type) [Field k] : Aw k := Ideal.Quotient.mk (Jd k) (X 1)

open Classical in
noncomputable def BA (k : Type) [Field k] : Finset (Aw k) :=
  {1, xA k, yA k, xA k * xA k, xA k * yA k, yA k * yA k}

theorem memBA {k : Type} [Field k] (g : Aw k)
    (h : g = 1 ∨ g = xA k ∨ g = yA k ∨ g = xA k * xA k ∨ g = xA k * yA k ∨ g = yA k * yA k) :
    g ∈ Submodule.span k (BA k : Set (Aw k)) := by
  apply Submodule.subset_span
  unfold BA
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem span_BA (k : Type) [Field k] : ∀ a : Aw k, a ∈ Submodule.span k (BA k : Set (Aw k)) := by
  have mulX : ∀ v ∈ Submodule.span k (BA k : Set (Aw k)), ∀ i : Fin 2,
      v * Ideal.Quotient.mk (Jd k) (X i) ∈ Submodule.span k (BA k : Set (Aw k)) := by
    intro v hv i
    induction hv using Submodule.span_induction with
    | mem g hg =>
      unfold BA at hg
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hg
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
      · rw [one_mul]; fin_cases i <;> exact memBA _ (by simp)
      · fin_cases i <;> exact memBA _ (by simp)
      · fin_cases i
        · rw [mul_comm]; exact memBA _ (by simp)
        · exact memBA _ (by simp)
      · rw [show xA k * xA k * Ideal.Quotient.mk (Jd k) (X i) = 0 from tri_zero k 0 0 i]
        exact Submodule.zero_mem _
      · rw [show xA k * yA k * Ideal.Quotient.mk (Jd k) (X i) = 0 from tri_zero k 0 1 i]
        exact Submodule.zero_mem _
      · rw [show yA k * yA k * Ideal.Quotient.mk (Jd k) (X i) = 0 from tri_zero k 1 1 i]
        exact Submodule.zero_mem _
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (memBA _ (by simp))
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | mul_X p i hp => rw [map_mul]; exact mulX _ hp i

theorem Aw_finite (k : Type) [Field k] : Module.Finite k (Aw k) :=
  ⟨⟨BA k, eq_top_iff.2 (fun a _ => span_BA k a)⟩⟩

theorem Aw_finrank (k : Type) [Field k] : Module.finrank k (Aw k) ≤ 6 := by
  have h1 := finrank_span_finset_le_card (R := k) (BA k)
  have htop : Submodule.span k (BA k : Set (Aw k)) = ⊤ := eq_top_iff.2 (fun a _ => span_BA k a)
  unfold Set.finrank at h1
  rw [htop, finrank_top] at h1
  refine le_trans h1 ?_
  classical
  unfold BA
  convert Finset.card_le_six

theorem Aw_h3 (k : Type) [Field k] : ∀ u v w : Aw k, IsNilpotent u → IsNilpotent v →
    IsNilpotent w → u * v * w = 0 := by
  intro u v w hu hv hw
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact triple_mem _ (const_memI p (nil_cc p hu)) (const_memI q (nil_cc q hv))
    (const_memI r (nil_cc r hw))

theorem Aw_h4 (k : Type) [Field k] : ∃ u v : Aw k, IsNilpotent u ∧ IsNilpotent v ∧
    LinearIndependent k ![u * u, u * v, v * v] := by
  refine ⟨xA k, yA k, ⟨3, cube_zero _ (by simp)⟩, ⟨3, cube_zero _ (by simp)⟩, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
  set P : MvPolynomial (Fin 2) k := C (g 0) * (X 0 * X 0) + C (g 1) * (X 0 * X 1) +
    C (g 2) * (X 1 * X 1) with hP
  have hmk : Ideal.Quotient.mk (Jd k) P = 0 := by
    rw [← hg, hP, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← MvPolynomial.algebraMap_eq,
      Ideal.Quotient.mk_algebraMap, Ideal.Quotient.mk_algebraMap, Ideal.Quotient.mk_algebraMap]
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_pow_idealOfVars_iff] at hmk
  have hhom : P.IsHomogeneous 2 := by
    have h00 : (X 0 * X 0 : MvPolynomial (Fin 2) k).IsHomogeneous 2 :=
      (isHomogeneous_X k 0).mul (isHomogeneous_X k 0)
    have h01 : (X 0 * X 1 : MvPolynomial (Fin 2) k).IsHomogeneous 2 :=
      (isHomogeneous_X k 0).mul (isHomogeneous_X k 1)
    have h11 : (X 1 * X 1 : MvPolynomial (Fin 2) k).IsHomogeneous 2 :=
      (isHomogeneous_X k 1).mul (isHomogeneous_X k 1)
    exact ((h00.C_mul _).add (h01.C_mul _)).add (h11.C_mul _)
  have hP0 : P = 0 := by
    ext m
    rw [coeff_zero]
    by_contra h
    have h3 := hmk m (mem_support_iff.2 h)
    exact h (hhom.coeff_eq_zero (by omega))
  have e1 := congrArg (MvPolynomial.eval ![(1 : k), 0]) hP0
  have e2 := congrArg (MvPolynomial.eval ![(0 : k), 1]) hP0
  have e3 := congrArg (MvPolynomial.eval ![(1 : k), 1]) hP0
  simp [hP] at e1 e2 e3
  intro i
  fin_cases i
  · simpa using e1
  · simp only [Fin.mk_one]; rw [e1, e2] at e3; simpa using e3
  · simpa using e2

theorem Aw_local (k : Type) [Field k] : IsLocalRing (Aw k) := by
  have : Nontrivial (Aw k) := (epsA k).domain_nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun a => ?_)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  by_cases h : constantCoeff p = 0
  · right
    rw [← map_one (Ideal.Quotient.mk (Jd k)), ← map_sub]
    exact unit_of _ (by rw [map_sub, map_one, h, sub_zero]; exact one_ne_zero)
  · left
    exact unit_of _ h

end MSE384902Aux

open MSE384902Aux in
theorem OMA.solution : type_of% @OMA.S_mse_384902.main := by
  intro k _ _
  haveI := Aw_finite k
  exact ⟨Aw k, inferInstance, inferInstance, Aw_local k, IsArtinianRing.of_finite k (Aw k),
    Aw_finite k, not_monomial_of (Aw k) (Aw_finrank k) (Aw_h3 k) (Aw_h4 k)⟩
