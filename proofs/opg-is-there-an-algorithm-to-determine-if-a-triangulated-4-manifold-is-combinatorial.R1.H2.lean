import OMAReductions.R_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial_R1
import Mathlib

section Proof

open OMA.S_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial
open OMA.R_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial_R1

-- Section 1: Primitive recursive combinators
private lemma nat_pow_primrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private lemma nat_testBit_primrec : Primrec₂ Nat.testBit := by
  have h : Primrec₂ (fun m x : ℕ => decide ((m / 2 ^ x) % 2 = 1)) :=
    (Primrec.eq.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp Primrec.fst (nat_pow_primrec.comp (Primrec.const 2) Primrec.snd))
        (Primrec.const 2))
      (Primrec.const 1)).decide
  exact h.of_eq fun _ _ => Nat.testBit_eq_decide_div_mod_eq.symm

private def hasBit (m x : ℕ) : Prop := m.testBit x = true

private instance : DecidableRel hasBit := fun _ _ => inferInstanceAs (Decidable (_ = _))

private lemma hasBit_primrec : PrimrecRel hasBit :=
  Primrec.eq.comp (nat_testBit_primrec.comp Primrec.fst Primrec.snd) (Primrec.const true)

private lemma primrecPred_iff {ctx : Type*} [Primcodable ctx] {P Q : ctx → Prop}
    (hP : PrimrecPred P) (hQ : PrimrecPred Q) :
    PrimrecPred fun c => P c ↔ Q c :=
  ((hP.and hQ).or (hP.not.and hQ.not)).of_eq fun _ => by tauto

private lemma primrecPred_imp {ctx : Type*} [Primcodable ctx] {P Q : ctx → Prop}
    (hP : PrimrecPred P) (hQ : PrimrecPred Q) :
    PrimrecPred fun c => P c → Q c :=
  (hP.not.or hQ).of_eq fun _ => imp_iff_not_or.symm

private lemma primrecPred_exists_mem {ctx α : Type*} [Primcodable ctx] [Primcodable α]
    {l : ctx → List α} {P : ctx × α → Prop}
    (hl : Primrec l) (hP : PrimrecPred P) :
    PrimrecPred fun c => ∃ x ∈ l c, P (c, x) := by
  have h1 : PrimrecRel (fun (x : α) (c : ctx) => P (c, x)) :=
    hP.comp (Primrec.snd.pair Primrec.fst)
  exact h1.exists_mem_list.comp hl Primrec.id

private lemma primrecPred_forall_mem {ctx α : Type*} [Primcodable ctx] [Primcodable α]
    {l : ctx → List α} {P : ctx × α → Prop}
    (hl : Primrec l) (hP : PrimrecPred P) :
    PrimrecPred fun c => ∀ x ∈ l c, P (c, x) := by
  have h1 : PrimrecRel (fun (x : α) (c : ctx) => P (c, x)) :=
    hP.comp (Primrec.snd.pair Primrec.fst)
  exact h1.forall_mem_list.comp hl Primrec.id

private lemma primrecPred_exists_lt {ctx : Type*} [Primcodable ctx]
    {bound : ctx → ℕ} {P : ctx × ℕ → Prop}
    (hb : Primrec bound) (hP : PrimrecPred P) :
    PrimrecPred fun c => ∃ x < bound c, P (c, x) :=
  (primrecPred_exists_mem (Primrec.list_range.comp hb) hP).of_eq fun _ => by simp

private lemma primrecPred_forall_lt {ctx : Type*} [Primcodable ctx]
    {bound : ctx → ℕ} {P : ctx × ℕ → Prop}
    (hb : Primrec bound) (hP : PrimrecPred P) :
    PrimrecPred fun c => ∀ x < bound c, P (c, x) :=
  (primrecPred_forall_mem (Primrec.list_range.comp hb) hP).of_eq fun _ => by simp

private lemma primrec_filter {ctx α : Type*} [Primcodable ctx] [Primcodable α]
    {l : ctx → List α} {P : ctx × α → Prop} [∀ c, DecidablePred fun x => P (c, x)]
    (hl : Primrec l) (hP : PrimrecPred P) :
    Primrec fun c => (l c).filter (fun x => decide (P (c, x))) := by
  have h1 : PrimrecRel (fun (x : α) (c : ctx) => P (c, x)) :=
    hP.comp (Primrec.snd.pair Primrec.fst)
  let : DecidableRel (fun (x : α) (c : ctx) => P (c, x)) := fun x c => inferInstance
  refine (h1.listFilter.comp hl Primrec.id).of_eq fun c => ?_
  apply List.filter_congr
  intro x _
  congr

private def popcount (b u : ℕ) : ℕ :=
  ((List.range b).filter (fun x => decide (hasBit u x))).length

private lemma popcount_primrec : Primrec₂ popcount :=
  Primrec.list_length.comp <|
    primrec_filter (Primrec.list_range.comp Primrec.fst)
      (hasBit_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

private def dedupL (xs : List ℕ) : List ℕ :=
  xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) []

private lemma dedupL_primrec : Primrec dedupL := by
  have idP := Primrec.id (α := List ℕ × (List ℕ × ℕ))
  have pAcc := Primrec.fst.comp (Primrec.snd.comp idP)
  have pX := Primrec.snd.comp (Primrec.snd.comp idP)
  have idQ := Primrec.id (α := (List ℕ × (List ℕ × ℕ)) × ℕ)
  have hmem : PrimrecPred fun p : List ℕ × (List ℕ × ℕ) => p.2.2 ∈ p.2.1 :=
    (primrecPred_exists_mem pAcc
      (Primrec.eq.comp (Primrec.snd.comp idQ) (pX.comp (Primrec.fst.comp idQ)))).of_eq
      fun _ => by simp
  exact Primrec.list_foldl Primrec.id (Primrec.const ([] : List ℕ))
    (Primrec.ite hmem pAcc (Primrec.list_concat.comp pAcc pX)).to₂

private lemma dedupL_aux (xs acc : List ℕ) (hnd : acc.Nodup) :
    (xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) acc).Nodup ∧
    ∀ z, z ∈ xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) acc ↔ z ∈ acc ∨ z ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [hnd]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split_ifs with hx
    · obtain ⟨h1, h2⟩ := ih acc hnd
      refine ⟨h1, fun z => (h2 z).trans ?_⟩
      simp only [List.mem_cons]
      exact ⟨fun h => h.elim Or.inl (fun hxs => Or.inr (Or.inr hxs)),
        fun h => h.elim Or.inl (fun h' => h'.elim (fun hzx => Or.inl (hzx ▸ hx)) Or.inr)⟩
    · have hnd' : (acc ++ [x]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton x, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        exact fun hax => hx (hax ▸ ha)
      obtain ⟨h1, h2⟩ := ih (acc ++ [x]) hnd'
      refine ⟨h1, fun z => (h2 z).trans ?_⟩
      simp [or_assoc]

private lemma dedupL_nodup (xs : List ℕ) : (dedupL xs).Nodup :=
  (dedupL_aux xs [] List.nodup_nil).1

private lemma mem_dedupL {xs : List ℕ} {z : ℕ} : z ∈ dedupL xs ↔ z ∈ xs := by
  unfold dedupL
  simpa using (dedupL_aux xs [] List.nodup_nil).2 z

private def vertsL (L : List (List ℕ)) : List ℕ := dedupL L.flatten

private lemma vertsL_primrec : Primrec vertsL :=
  dedupL_primrec.comp Primrec.list_flatten

private def evalMap (b G x : ℕ) : ℕ := (G / (b + 1) ^ x) % (b + 1)

private lemma evalMap_primrec : Primrec fun p : (ℕ × ℕ) × ℕ => evalMap p.1.1 p.1.2 p.2 := by
  have hb1 : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp Primrec.fst)
  exact Primrec.nat_mod.comp
    (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) (nat_pow_primrec.comp hb1 Primrec.snd))
    hb1

-- Section 2: Bitmask bijections
private def fsetOf (b s : ℕ) : Finset ℕ :=
  (Finset.range b).filter (fun x => s.testBit x)

private lemma mem_fsetOf {b s x : ℕ} : x ∈ fsetOf b s ↔ x < b ∧ hasBit s x := by
  simp [fsetOf, hasBit]

private lemma fsetOf_subset_range (b s : ℕ) : fsetOf b s ⊆ Finset.range b :=
  Finset.filter_subset _ _

private lemma fsetOf_card (b s : ℕ) : (fsetOf b s).card = popcount b s := by
  unfold fsetOf popcount hasBit
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.range_add_one, List.range_succ, Finset.filter_insert, List.filter_append]
    split_ifs with h <;> simp [h, ih]

private lemma fsetOf_injOn {b s₁ s₂ : ℕ} (h₁ : s₁ < 2 ^ b) (h₂ : s₂ < 2 ^ b)
    (heq : fsetOf b s₁ = fsetOf b s₂) : s₁ = s₂ := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < b
  · have hmem : i ∈ fsetOf b s₁ ↔ i ∈ fsetOf b s₂ := by rw [heq]
    simp only [mem_fsetOf, hi, true_and, hasBit] at hmem
    cases h1 : s₁.testBit i <;> cases h2 : s₂.testBit i <;> simp_all
  · have hbi : 2 ^ b ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h₁ hbi),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h₂ hbi)]

private lemma exists_fsetOf_of_subset {b : ℕ} {f : Finset ℕ} (hf : f ⊆ Finset.range b) :
    ∃ s < 2 ^ b, fsetOf b s = f := by
  have hsub : (Finset.range (2 ^ b)).image (fsetOf b) ⊆ (Finset.range b).powerset := by
    intro g hg
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hg
    exact Finset.mem_powerset.mpr (fsetOf_subset_range b s)
  have hcard : ((Finset.range (2 ^ b)).image (fsetOf b)).card = ((Finset.range b).powerset).card := by
    rw [Finset.card_image_of_injOn, Finset.card_range, Finset.card_powerset, Finset.card_range]
    intro s₁ hs₁ s₂ hs₂ h
    exact fsetOf_injOn (Finset.mem_range.mp hs₁) (Finset.mem_range.mp hs₂) h
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hmem : f ∈ (Finset.range (2 ^ b)).image (fsetOf b) := by
    rw [heq]
    exact Finset.mem_powerset.mpr hf
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hmem
  exact ⟨s, Finset.mem_range.mp hs, rfl⟩

private def cxOf (b M : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range (2 ^ b)).filter (fun s => M.testBit s)).image (fsetOf b)

private lemma mem_cxOf_fsetOf {b M s : ℕ} (hs : s < 2 ^ b) :
    fsetOf b s ∈ cxOf b M ↔ hasBit M s := by
  unfold cxOf hasBit
  constructor
  · intro h
    obtain ⟨s', hs', heq⟩ := Finset.mem_image.mp h
    rw [Finset.mem_filter, Finset.mem_range] at hs'
    have hss := fsetOf_injOn hs'.1 hs heq
    exact hss ▸ hs'.2
  · intro h
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, h⟩)

private lemma cxOf_vertices_lt (b M : ℕ) : ∀ x ∈ (cxOf b M).biUnion id, x < b := by
  intro x hx
  obtain ⟨f, hf, hxf⟩ := mem_vertices.mp hx
  unfold cxOf at hf
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hf
  exact (mem_fsetOf.mp hxf).1

private lemma subset_powerset_of_vertices_lt {b : ℕ} {K : Finset (Finset ℕ)}
    (hK : ∀ x ∈ K.biUnion id, x < b) : K ⊆ (Finset.range b).powerset := by
  intro f hf
  rw [Finset.mem_powerset]
  intro x hx
  exact Finset.mem_range.mpr (hK x (mem_vertices.mpr ⟨f, hf, hx⟩))

private lemma bounded_cx_eq_iff {b : ℕ} {X Y : Finset (Finset ℕ)}
    (hX : ∀ x ∈ X.biUnion id, x < b) (hY : ∀ x ∈ Y.biUnion id, x < b) :
    X = Y ↔ ∀ s < 2 ^ b, (fsetOf b s ∈ X ↔ fsetOf b s ∈ Y) := by
  constructor
  · rintro rfl _ _
    exact Iff.rfl
  · intro h
    ext f
    constructor
    · intro hf
      have hfsub := Finset.mem_powerset.mp (subset_powerset_of_vertices_lt hX hf)
      obtain ⟨s, hs, rfl⟩ := exists_fsetOf_of_subset hfsub
      exact (h s hs).mp hf
    · intro hf
      have hfsub := Finset.mem_powerset.mp (subset_powerset_of_vertices_lt hY hf)
      obtain ⟨s, hs, rfl⟩ := exists_fsetOf_of_subset hfsub
      exact (h s hs).mpr hf

private lemma cxOf_ext_iff {b M : ℕ} {K : Finset (Finset ℕ)}
    (hK : ∀ x ∈ K.biUnion id, x < b) :
    cxOf b M = K ↔ ∀ s < 2 ^ b, (hasBit M s ↔ fsetOf b s ∈ K) := by
  rw [bounded_cx_eq_iff (cxOf_vertices_lt b M) hK]
  exact forall₂_congr fun s hs => ⟨fun h => (mem_cxOf_fsetOf hs).symm.trans h,
    fun h => (mem_cxOf_fsetOf hs).trans h⟩

private lemma cxOf_injOn {b M₁ M₂ : ℕ} (h₁ : M₁ < 2 ^ (2 ^ b)) (h₂ : M₂ < 2 ^ (2 ^ b))
    (heq : cxOf b M₁ = cxOf b M₂) : M₁ = M₂ := by
  apply Nat.eq_of_testBit_eq
  intro s
  by_cases hs : s < 2 ^ b
  · have hmem : fsetOf b s ∈ cxOf b M₁ ↔ fsetOf b s ∈ cxOf b M₂ := by rw [heq]
    simp only [mem_cxOf_fsetOf hs, hasBit] at hmem
    cases hM1 : M₁.testBit s <;> cases hM2 : M₂.testBit s <;> simp_all
  · have hbs : 2 ^ (2 ^ b) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hs)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h₁ hbs),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h₂ hbs)]

private lemma exists_cxOf_of_bounded {b : ℕ} {K : Finset (Finset ℕ)}
    (hK : ∀ x ∈ K.biUnion id, x < b) :
    ∃ M < 2 ^ (2 ^ b), cxOf b M = K := by
  have hsub : (Finset.range (2 ^ (2 ^ b))).image (cxOf b) ⊆
      ((Finset.range b).powerset).powerset := by
    intro A hA
    obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.mem_powerset.mpr (subset_powerset_of_vertices_lt (cxOf_vertices_lt b M))
  have hcard : ((Finset.range (2 ^ (2 ^ b))).image (cxOf b)).card =
      (((Finset.range b).powerset).powerset).card := by
    rw [Finset.card_image_of_injOn, Finset.card_range, Finset.card_powerset,
      Finset.card_powerset, Finset.card_range]
    intro M₁ hM₁ M₂ hM₂ h
    exact cxOf_injOn (Finset.mem_range.mp hM₁) (Finset.mem_range.mp hM₂) h
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hmem : K ∈ (Finset.range (2 ^ (2 ^ b))).image (cxOf b) := by
    rw [heq]
    exact Finset.mem_powerset.mpr (subset_powerset_of_vertices_lt hK)
  obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hmem
  exact ⟨M, Finset.mem_range.mp hM, rfl⟩

-- Section 3: Permutation extension and base-(b+1) encoding
private lemma extend_injOn (S : Finset ℕ) (h : ℕ → ℕ)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, h x = h y → x = y) :
    ∃ e : Equiv.Perm ℕ, ∀ x ∈ S, e x = h x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert a S ha ih =>
    have hinjS : ∀ x ∈ S, ∀ y ∈ S, h x = h y → x = y := fun x hx y hy =>
      hinj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    obtain ⟨e, he⟩ := ih hinjS
    refine ⟨e.trans (Equiv.swap (e a) (h a)), ?_⟩
    intro x hx
    rw [Equiv.trans_apply]
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact Equiv.swap_apply_left (e x) (h x)
    · have hxa : x ≠ a := ne_of_mem_of_not_mem hxS ha
      have hexa : e x ≠ e a := e.injective.ne hxa
      have hexha : e x ≠ h a := by
        rw [he x hxS]
        exact fun hEq => hxa (hinj x (Finset.mem_insert_of_mem hxS) a (Finset.mem_insert_self a S) hEq)
      rw [Equiv.swap_apply_of_ne_of_ne hexa hexha]
      exact he x hxS

private lemma exists_encodeMap_aux (m n : ℕ) (hm : 0 < m) (g : ℕ → ℕ)
    (hg : ∀ x < n, g x < m) :
    ∃ G < m ^ n, ∀ x < n, (G / m ^ x) % m = g x := by
  induction n with
  | zero => exact ⟨0, by simp, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  | succ n ih =>
    obtain ⟨G₀, hG₀, hdig⟩ := ih fun x hx => hg x (Nat.lt_succ_of_lt hx)
    refine ⟨G₀ + g n * m ^ n, ?_, ?_⟩
    · have hgn : g n + 1 ≤ m := hg n (Nat.lt_succ_self n)
      calc G₀ + g n * m ^ n < m ^ n + g n * m ^ n := Nat.add_lt_add_right hG₀ _
        _ = (g n + 1) * m ^ n := by ring
        _ ≤ m * m ^ n := Nat.mul_le_mul_right _ hgn
        _ = m ^ (n + 1) := by ring
    · intro x hx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
      · have hpow : 0 < m ^ x := Nat.pow_pos hm
        set d := n - x - 1
        have hd : n = d + 1 + x := by omega
        have hpowEq : m ^ n = m ^ d * m * m ^ x := by
          rw [hd, pow_add, pow_succ]
        have hEq : G₀ + g n * m ^ n = G₀ + (g n * m ^ d * m) * m ^ x := by
          rw [hpowEq]
          ring
        rw [hEq, Nat.add_mul_div_right G₀ _ hpow, Nat.add_mul_mod_self_right]
        exact hdig x hlt
      · have hpow : 0 < m ^ x := Nat.pow_pos hm
        rw [Nat.add_mul_div_right G₀ (g x) hpow, Nat.div_eq_of_lt hG₀, zero_add,
          Nat.mod_eq_of_lt (hg x (Nat.lt_succ_self x))]

private lemma exists_encodeMap (b : ℕ) (g : ℕ → ℕ) (hg : ∀ x < b, g x < b + 1) :
    ∃ G < (b + 1) ^ b, ∀ x < b, evalMap b G x = g x :=
  exists_encodeMap_aux (b + 1) b (Nat.succ_pos b) g hg

-- Section 4: Bounded-quantifier predicates and Finset equivalences
private def subPred (b u s : ℕ) : Prop := ∀ x < b, hasBit u x → hasBit s x

private instance (b u : ℕ) : DecidablePred (subPred b u) :=
  fun _ => inferInstanceAs (Decidable (∀ x < b, _))

private lemma subPred_iff {b u s : ℕ} : subPred b u s ↔ fsetOf b u ⊆ fsetOf b s := by
  unfold subPred
  constructor
  · intro h x hx
    rw [mem_fsetOf] at hx ⊢
    exact ⟨hx.1, h x hx.1 hx.2⟩
  · intro h x hxb hux
    exact (mem_fsetOf.mp (h (mem_fsetOf.mpr ⟨hxb, hux⟩))).2

private lemma subPred_primrec : PrimrecPred fun p : (ℕ × ℕ) × ℕ => subPred p.1.1 p.1.2 p.2 :=
  primrecPred_forall_lt (Primrec.fst.comp Primrec.fst)
    (primrecPred_imp
      (hasBit_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (hasBit_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

private def eraPred (b u v z s : ℕ) : Prop :=
  ∀ x < b, (hasBit s x ↔ (hasBit u x ∨ hasBit v x) ∧ x ≠ z)

private instance (b u v z : ℕ) : DecidablePred (eraPred b u v z) :=
  fun _ => inferInstanceAs (Decidable (∀ x < b, _))

private lemma eraPred_iff {b u v z s : ℕ} :
    eraPred b u v z s ↔ fsetOf b s = (fsetOf b u ∪ fsetOf b v).erase z := by
  unfold eraPred
  constructor
  · intro h
    ext x
    by_cases hxb : x < b
    · simp only [mem_fsetOf, Finset.mem_erase, Finset.mem_union, hxb, true_and]
      exact (h x hxb).trans and_comm
    · have hns : x ∉ fsetOf b s := fun hm => hxb (mem_fsetOf.mp hm).1
      have hnu : x ∉ (fsetOf b u ∪ fsetOf b v).erase z := by
        simp [mem_fsetOf, hxb]
      simp [hns, hnu]
  · intro h x hxb
    have hmem : x ∈ fsetOf b s ↔ x ∈ (fsetOf b u ∪ fsetOf b v).erase z := by rw [h]
    simpa only [mem_fsetOf, Finset.mem_erase, Finset.mem_union, hxb, true_and, and_comm] using hmem

private lemma eraPred_primrec :
    PrimrecPred fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
      eraPred p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 := by
  have idP := Primrec.id (α := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ)
  have pb := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp idP)))
  have idD := Primrec.id (α := ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ)
  have d1 := Primrec.fst.comp idD
  have dx := Primrec.snd.comp idD
  have hs := Primrec.snd.comp d1
  have hz := Primrec.snd.comp (Primrec.fst.comp d1)
  have hv := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp d1))
  have hu := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp d1)))
  exact primrecPred_forall_lt pb <|
    primrecPred_iff
      (hasBit_primrec.comp hs dx)
      (((hasBit_primrec.comp hu dx).or (hasBit_primrec.comp hv dx)).and
        (Primrec.eq.comp dx hz).not)

private def pachnerPred (b M₁ M₂ : ℕ) : Prop :=
  ∃ u < 2 ^ b, ∃ v < 2 ^ b,
    (∃ x < b, hasBit u x) ∧
    (∃ x < b, hasBit v x) ∧
    (∀ x < b, ¬ (hasBit u x ∧ hasBit v x)) ∧
    popcount b u + popcount b v = 6 ∧
    (∀ s < 2 ^ b,
      (hasBit M₁ s ∧ subPred b u s) ↔ ∃ z < b, hasBit v z ∧ eraPred b u v z s) ∧
    (∀ s < 2 ^ b, hasBit M₁ s → ¬ subPred b v s) ∧
    (∀ s < 2 ^ b,
      hasBit M₂ s ↔
      (hasBit M₁ s ∧ ¬ subPred b u s) ∨ (∃ y < b, hasBit u y ∧ eraPred b u v y s))

private instance (b : ℕ) : DecidableRel (pachnerPred b) :=
  fun _ _ => inferInstanceAs (Decidable (∃ u < 2 ^ b, _))

private lemma pachnerPred_primrec :
    PrimrecPred fun p : (ℕ × ℕ) × ℕ => pachnerPred p.1.1 p.1.2 p.2 := by
  have hb0 : Primrec fun p : (ℕ × ℕ) × ℕ => 2 ^ p.1.1 :=
    nat_pow_primrec.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)
  have hb1 : Primrec fun p : ((ℕ × ℕ) × ℕ) × ℕ => 2 ^ p.1.1.1 :=
    nat_pow_primrec.comp (Primrec.const 2) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have cb : Primrec fun c : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => c.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have cM1 : Primrec fun c : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => c.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have cM2 : Primrec fun c : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => c.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have cu : Primrec fun c : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => c.1.2 :=
    Primrec.snd.comp Primrec.fst
  have cv : Primrec fun c : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => c.2 :=
    Primrec.snd
  have c2b : Primrec fun c : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => 2 ^ c.1.1.1.1 :=
    nat_pow_primrec.comp (Primrec.const 2) cb
  have idCX := Primrec.id (α := ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ)
  have cx1 := Primrec.fst.comp idCX
  have cxx := Primrec.snd.comp idCX
  have p1 := primrecPred_exists_lt cb (hasBit_primrec.comp (cu.comp cx1) cxx)
  have p2 := primrecPred_exists_lt cb (hasBit_primrec.comp (cv.comp cx1) cxx)
  have p3 := primrecPred_forall_lt cb
    (((hasBit_primrec.comp (cu.comp cx1) cxx).and
      (hasBit_primrec.comp (cv.comp cx1) cxx)).not)
  have p4 : PrimrecPred fun c : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
      popcount c.1.1.1.1 c.1.2 + popcount c.1.1.1.1 c.2 = 6 :=
    Primrec.eq.comp
      (Primrec.nat_add.comp (popcount_primrec.comp cb cu) (popcount_primrec.comp cb cv))
      (Primrec.const 6)
  have db := cb.comp cx1
  have dM1 := cM1.comp cx1
  have dM2 := cM2.comp cx1
  have du := cu.comp cx1
  have dv := cv.comp cx1
  have ds := cxx
  have dSubU := subPred_primrec.comp ((db.pair du).pair ds)
  have dSubV := subPred_primrec.comp ((db.pair dv).pair ds)
  have idE := Primrec.id (α := (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ)
  have e1 := Primrec.fst.comp idE
  have ez := Primrec.snd.comp idE
  have eb := db.comp e1
  have eu := du.comp e1
  have ev := dv.comp e1
  have es := ds.comp e1
  have eEra := eraPred_primrec.comp ((((eb.pair eu).pair ev).pair ez).pair es)
  have p5 := primrecPred_forall_lt c2b <|
    primrecPred_iff
      ((hasBit_primrec.comp dM1 ds).and dSubU)
      (primrecPred_exists_lt db ((hasBit_primrec.comp ev ez).and eEra))
  have p6 := primrecPred_forall_lt c2b <|
    primrecPred_imp (hasBit_primrec.comp dM1 ds) dSubV.not
  have p7 := primrecPred_forall_lt c2b <|
    primrecPred_iff
      (hasBit_primrec.comp dM2 ds)
      (((hasBit_primrec.comp dM1 ds).and dSubU.not).or
        (primrecPred_exists_lt db ((hasBit_primrec.comp eu ez).and eEra)))
  exact primrecPred_exists_lt hb0
    (primrecPred_exists_lt hb1 (p1.and (p2.and (p3.and (p4.and (p5.and (p6.and p7)))))))

private lemma pachnerPred_iff {b M₁ M₂ : ℕ} :
    pachnerPred b M₁ M₂ ↔ PachnerMove 4 (cxOf b M₁) (cxOf b M₂) := by
  constructor
  · rintro ⟨u, hu, v, hv, ⟨x₀, hx₀b, hx₀u⟩, ⟨y₀, hy₀b, hy₀v⟩, hdisj, hcard, hfilt, hnot, hB⟩
    refine ⟨fsetOf b u, fsetOf b v, ⟨x₀, mem_fsetOf.mpr ⟨hx₀b, hx₀u⟩⟩,
      ⟨y₀, mem_fsetOf.mpr ⟨hy₀b, hy₀v⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxu hxv
      exact hdisj x (mem_fsetOf.mp hxu).1 ⟨(mem_fsetOf.mp hxu).2, (mem_fsetOf.mp hxv).2⟩
    · rw [fsetOf_card, fsetOf_card]
      exact hcard
    · apply (bounded_cx_eq_iff (fun x hx => ?_) (fun x hx => ?_)).mpr
      · intro s hs
        rw [Finset.mem_filter, mem_cxOf_fsetOf hs, ← subPred_iff]
        refine (hfilt s hs).trans ?_
        constructor
        · rintro ⟨z, hzb, hzv, hera⟩
          exact Finset.mem_image.mpr ⟨z, mem_fsetOf.mpr ⟨hzb, hzv⟩, (eraPred_iff.mp hera).symm⟩
        · intro himg
          obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp himg
          obtain ⟨hzb, hzv⟩ := mem_fsetOf.mp hz
          exact ⟨z, hzb, hzv, eraPred_iff.mpr heq.symm⟩
      · obtain ⟨f, hf, hxf⟩ := mem_vertices.mp hx
        exact cxOf_vertices_lt b M₁ x (mem_vertices.mpr ⟨f, (Finset.mem_filter.mp hf).1, hxf⟩)
      · obtain ⟨f, hf, hxf⟩ := mem_vertices.mp hx
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hf
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hxf) with h | h <;>
          exact (mem_fsetOf.mp h).1
    · intro f hf
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hf
      rw [Finset.mem_filter, Finset.mem_range] at hs
      rw [← subPred_iff]
      exact hnot s hs.1 hs.2
    · apply (cxOf_ext_iff (fun x hx => ?_)).mpr
      · intro s hs
        refine (hB s hs).trans ?_
        rw [Finset.mem_union, Finset.mem_filter, mem_cxOf_fsetOf hs, ← subPred_iff]
        refine or_congr_right ?_
        constructor
        · rintro ⟨y, hyb, hyu, hera⟩
          exact Finset.mem_image.mpr ⟨y, mem_fsetOf.mpr ⟨hyb, hyu⟩, (eraPred_iff.mp hera).symm⟩
        · intro himg
          obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp himg
          obtain ⟨hyb, hyu⟩ := mem_fsetOf.mp hy
          exact ⟨y, hyb, hyu, eraPred_iff.mpr heq.symm⟩
      · obtain ⟨f, hf, hxf⟩ := mem_vertices.mp hx
        rcases Finset.mem_union.mp hf with h | h
        · exact cxOf_vertices_lt b M₁ x (mem_vertices.mpr ⟨f, (Finset.mem_filter.mp h).1, hxf⟩)
        · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h
          rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hxf) with h' | h' <;>
            exact (mem_fsetOf.mp h').1
  · rintro ⟨σ, τ, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, hdisj, hcard, hfilt, hnot, hB⟩
    have hσsub : σ ⊆ Finset.range b := by
      intro y hy
      have hyne : y ≠ y₀ := Finset.disjoint_left.mp hdisj hy |> fun h hEq => h (hEq ▸ hy₀)
      have hmemf : (σ ∪ τ).erase y₀ ∈ cxOf b M₁ := by
        have : (σ ∪ τ).erase y₀ ∈ τ.image (fun x => (σ ∪ τ).erase x) :=
          Finset.mem_image_of_mem _ hy₀
        rw [← hfilt] at this
        exact (Finset.mem_filter.mp this).1
      exact Finset.mem_range.mpr (cxOf_vertices_lt b M₁ y
        (mem_vertices.mpr ⟨_, hmemf, Finset.mem_erase.mpr ⟨hyne, Finset.mem_union_left _ hy⟩⟩))
    have hτsub : τ ⊆ Finset.range b := by
      intro x hx
      have hxne : x ≠ x₀ := fun hEq => Finset.disjoint_left.mp hdisj hx₀ (hEq ▸ hx)
      have hmemf : (σ ∪ τ).erase x₀ ∈ cxOf b M₂ := by
        rw [hB]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx₀)
      exact Finset.mem_range.mpr (cxOf_vertices_lt b M₂ x
        (mem_vertices.mpr ⟨_, hmemf, Finset.mem_erase.mpr ⟨hxne, Finset.mem_union_right _ hx⟩⟩))
    obtain ⟨u, hu, rfl⟩ := exists_fsetOf_of_subset hσsub
    obtain ⟨v, hv, rfl⟩ := exists_fsetOf_of_subset hτsub
    refine ⟨u, hu, v, hv, ⟨x₀, (mem_fsetOf.mp hx₀).1, (mem_fsetOf.mp hx₀).2⟩,
      ⟨y₀, (mem_fsetOf.mp hy₀).1, (mem_fsetOf.mp hy₀).2⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hxb ⟨hxu, hxv⟩
      exact Finset.disjoint_left.mp hdisj (mem_fsetOf.mpr ⟨hxb, hxu⟩) (mem_fsetOf.mpr ⟨hxb, hxv⟩)
    · rw [← fsetOf_card, ← fsetOf_card]
      exact hcard
    · intro s hs
      have hiff : fsetOf b s ∈ (cxOf b M₁).filter (fun f => fsetOf b u ⊆ f) ↔
          fsetOf b s ∈ (fsetOf b v).image (fun x => (fsetOf b u ∪ fsetOf b v).erase x) := by
        rw [hfilt]
      rw [Finset.mem_filter, mem_cxOf_fsetOf hs, ← subPred_iff] at hiff
      refine hiff.trans ?_
      constructor
      · intro himg
        obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp himg
        obtain ⟨hzb, hzv⟩ := mem_fsetOf.mp hz
        exact ⟨z, hzb, hzv, eraPred_iff.mpr heq.symm⟩
      · rintro ⟨z, hzb, hzv, hera⟩
        exact Finset.mem_image.mpr ⟨z, mem_fsetOf.mpr ⟨hzb, hzv⟩, (eraPred_iff.mp hera).symm⟩
    · intro s hs hMs
      rw [subPred_iff]
      exact hnot (fsetOf b s) ((mem_cxOf_fsetOf hs).mpr hMs)
    · intro s hs
      have hiff : fsetOf b s ∈ cxOf b M₂ ↔
          fsetOf b s ∈ (cxOf b M₁).filter (fun f => ¬ fsetOf b u ⊆ f) ∪
            (fsetOf b u).image (fun y => (fsetOf b u ∪ fsetOf b v).erase y) := by
        rw [hB]
      rw [mem_cxOf_fsetOf hs, Finset.mem_union, Finset.mem_filter, mem_cxOf_fsetOf hs,
        ← subPred_iff] at hiff
      refine hiff.trans (or_congr_right ?_)
      constructor
      · intro himg
        obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp himg
        obtain ⟨hyb, hyu⟩ := mem_fsetOf.mp hy
        exact ⟨y, hyb, hyu, eraPred_iff.mpr heq.symm⟩
      · rintro ⟨y, hyb, hyu, hera⟩
        exact Finset.mem_image.mpr ⟨y, mem_fsetOf.mpr ⟨hyb, hyu⟩, (eraPred_iff.mp hera).symm⟩

private def inVerts (b M x : ℕ) : Prop := ∃ s < 2 ^ b, hasBit M s ∧ hasBit s x

private instance (b M : ℕ) : DecidablePred (inVerts b M) :=
  fun _ => inferInstanceAs (Decidable (∃ s < 2 ^ b, _))

private lemma inVerts_iff {b M x : ℕ} (hxb : x < b) :
    inVerts b M x ↔ x ∈ (cxOf b M).biUnion id := by
  unfold inVerts
  constructor
  · rintro ⟨s, hs, hMs, hsx⟩
    exact mem_vertices.mpr ⟨fsetOf b s, (mem_cxOf_fsetOf hs).mpr hMs, mem_fsetOf.mpr ⟨hxb, hsx⟩⟩
  · intro hx
    obtain ⟨f, hf, hxf⟩ := mem_vertices.mp hx
    unfold cxOf at hf
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hf
    rw [Finset.mem_filter, Finset.mem_range] at hs
    exact ⟨s, hs.1, hs.2, (mem_fsetOf.mp hxf).2⟩

private lemma inVerts_primrec : PrimrecPred fun p : (ℕ × ℕ) × ℕ => inVerts p.1.1 p.1.2 p.2 :=
  primrecPred_exists_lt
    (nat_pow_primrec.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst))
    ((hasBit_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).and
      (hasBit_primrec.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))

private def mapPred (b G s t : ℕ) : Prop :=
  ∀ y < b, (hasBit t y ↔ ∃ x < b, hasBit s x ∧ evalMap b G x = y)

private instance (b G s : ℕ) : DecidablePred (mapPred b G s) :=
  fun _ => inferInstanceAs (Decidable (∀ y < b, _))

private lemma mapPred_iff {b G s t : ℕ}
    (himg : ∀ x ∈ fsetOf b s, evalMap b G x < b) :
    mapPred b G s t ↔ fsetOf b t = (fsetOf b s).image (evalMap b G) := by
  unfold mapPred
  constructor
  · intro h
    ext y
    by_cases hyb : y < b
    · simp only [mem_fsetOf, Finset.mem_image, hyb, true_and]
      refine (h y hyb).trans ?_
      constructor
      · rintro ⟨x, hxb, hsx, rfl⟩
        exact ⟨x, ⟨hxb, hsx⟩, rfl⟩
      · rintro ⟨x, ⟨hxb, hsx⟩, rfl⟩
        exact ⟨x, hxb, hsx, rfl⟩
    · have hnt : y ∉ fsetOf b t := fun hm => hyb (mem_fsetOf.mp hm).1
      have hni : y ∉ (fsetOf b s).image (evalMap b G) := by
        intro hm
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
        exact hyb (himg x hx)
      simp [hnt, hni]
  · intro h y hyb
    have hmem : y ∈ fsetOf b t ↔ y ∈ (fsetOf b s).image (evalMap b G) := by rw [h]
    simp only [mem_fsetOf, Finset.mem_image, hyb, true_and] at hmem
    refine hmem.trans ?_
    constructor
    · rintro ⟨x, ⟨hxb, hsx⟩, rfl⟩
      exact ⟨x, hxb, hsx, rfl⟩
    · rintro ⟨x, hxb, hsx, rfl⟩
      exact ⟨x, ⟨hxb, hsx⟩, rfl⟩

private lemma mapPred_primrec :
    PrimrecPred fun p : ((ℕ × ℕ) × ℕ) × ℕ => mapPred p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  have idP := Primrec.id (α := ((ℕ × ℕ) × ℕ) × ℕ)
  have pb := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp idP))
  have idD := Primrec.id (α := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ)
  have d1 := Primrec.fst.comp idD
  have dy := Primrec.snd.comp idD
  have db := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp d1))
  have dG := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp d1))
  have ds := Primrec.snd.comp (Primrec.fst.comp d1)
  have dt := Primrec.snd.comp d1
  have idE := Primrec.id (α := ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ)
  have e1 := Primrec.fst.comp idE
  have ex := Primrec.snd.comp idE
  have eb := db.comp e1
  have eG := dG.comp e1
  have es := ds.comp e1
  have ey := dy.comp e1
  exact primrecPred_forall_lt pb <|
    primrecPred_iff
      (hasBit_primrec.comp dt dy)
      (primrecPred_exists_lt db
        ((hasBit_primrec.comp es ex).and
          (Primrec.eq.comp (evalMap_primrec.comp ((eb.pair eG).pair ex)) ey)))

private def relabelPred (b M₁ M₂ : ℕ) : Prop :=
  ∃ G < (b + 1) ^ b,
    (∀ x < b, inVerts b M₁ x → evalMap b G x < b) ∧
    (∀ x₁ < b, ∀ x₂ < b, inVerts b M₁ x₁ → inVerts b M₁ x₂ →
      evalMap b G x₁ = evalMap b G x₂ → x₁ = x₂) ∧
    (∀ t < 2 ^ b,
      hasBit M₂ t ↔ ∃ s < 2 ^ b, hasBit M₁ s ∧ mapPred b G s t)

private instance (b : ℕ) : DecidableRel (relabelPred b) :=
  fun _ _ => inferInstanceAs (Decidable (∃ G < (b + 1) ^ b, _))

private lemma relabelPred_primrec :
    PrimrecPred fun p : (ℕ × ℕ) × ℕ => relabelPred p.1.1 p.1.2 p.2 := by
  have hbpow : Primrec fun p : (ℕ × ℕ) × ℕ => (p.1.1 + 1) ^ p.1.1 :=
    nat_pow_primrec.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp Primrec.fst)
  have idC := Primrec.id (α := ((ℕ × ℕ) × ℕ) × ℕ)
  have cb := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp idC))
  have cM1 := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp idC))
  have cM2 := Primrec.snd.comp (Primrec.fst.comp idC)
  have cG := Primrec.snd.comp idC
  have c2b := nat_pow_primrec.comp (Primrec.const 2) cb
  have idD := Primrec.id (α := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ)
  have d1 := Primrec.fst.comp idD
  have dx := Primrec.snd.comp idD
  have db := cb.comp d1
  have dM1 := cM1.comp d1
  have dM2 := cM2.comp d1
  have dG := cG.comp d1
  have q1 := primrecPred_forall_lt cb <|
    primrecPred_imp
      (inVerts_primrec.comp ((db.pair dM1).pair dx))
      (Primrec.nat_lt.comp (evalMap_primrec.comp ((db.pair dG).pair dx)) db)
  have idE := Primrec.id (α := ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ)
  have e1 := Primrec.fst.comp idE
  have ex2 := Primrec.snd.comp idE
  have eb := db.comp e1
  have eM1 := dM1.comp e1
  have eG := dG.comp e1
  have ex1 := dx.comp e1
  have q2 := primrecPred_forall_lt cb <| primrecPred_forall_lt db <|
    primrecPred_imp (inVerts_primrec.comp ((eb.pair eM1).pair ex1)) <|
    primrecPred_imp (inVerts_primrec.comp ((eb.pair eM1).pair ex2)) <|
    primrecPred_imp
      (Primrec.eq.comp (evalMap_primrec.comp ((eb.pair eG).pair ex1))
        (evalMap_primrec.comp ((eb.pair eG).pair ex2)))
      (Primrec.eq.comp ex1 ex2)
  have d2b := c2b.comp d1
  have q3 := primrecPred_forall_lt c2b <|
    primrecPred_iff
      (hasBit_primrec.comp dM2 dx)
      (primrecPred_exists_lt d2b
        ((hasBit_primrec.comp eM1 ex2).and
          (mapPred_primrec.comp (((eb.pair eG).pair ex2).pair ex1))))
  exact primrecPred_exists_lt hbpow (q1.and (q2.and q3))

private lemma relabelPred_iff {b M₁ M₂ : ℕ} :
    relabelPred b M₁ M₂ ↔ Relabel (cxOf b M₁) (cxOf b M₂) := by
  constructor
  · rintro ⟨G, _, hbound, hinj, hmap⟩
    have hinjS : ∀ x₁ ∈ (cxOf b M₁).biUnion id, ∀ x₂ ∈ (cxOf b M₁).biUnion id,
        evalMap b G x₁ = evalMap b G x₂ → x₁ = x₂ := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hx₁b := cxOf_vertices_lt b M₁ x₁ hx₁
      have hx₂b := cxOf_vertices_lt b M₁ x₂ hx₂
      exact hinj x₁ hx₁b x₂ hx₂b ((inVerts_iff hx₁b).mpr hx₁) ((inVerts_iff hx₂b).mpr hx₂) heq
    obtain ⟨e, he⟩ := extend_injOn ((cxOf b M₁).biUnion id) (evalMap b G) hinjS
    refine ⟨e.toEmbedding, ?_⟩
    have himgEq : ∀ s < 2 ^ b, hasBit M₁ s →
        (fsetOf b s).map e.toEmbedding = (fsetOf b s).image (evalMap b G) ∧
        ∀ x ∈ fsetOf b s, evalMap b G x < b := by
      intro s hs hMs
      have hmemV : ∀ x ∈ fsetOf b s, x ∈ (cxOf b M₁).biUnion id := fun x hx =>
        mem_vertices.mpr ⟨fsetOf b s, (mem_cxOf_fsetOf hs).mpr hMs, hx⟩
      refine ⟨?_, fun x hx => hbound x (mem_fsetOf.mp hx).1
        ((inVerts_iff (mem_fsetOf.mp hx).1).mpr (hmemV x hx))⟩
      rw [Finset.map_eq_image]
      exact Finset.image_congr fun x hx => he x (hmemV x hx)
    apply (cxOf_ext_iff (fun y hy => ?_)).mpr
    · intro t ht
      refine (hmap t ht).trans ?_
      constructor
      · rintro ⟨s, hs, hMs, hmp⟩
        obtain ⟨heqMap, hbS⟩ := himgEq s hs hMs
        have hft := (mapPred_iff hbS).mp hmp
        exact Finset.mem_image.mpr ⟨fsetOf b s, (mem_cxOf_fsetOf hs).mpr hMs,
          heqMap.trans hft.symm⟩
      · intro himg
        obtain ⟨f, hf, hfeq⟩ := Finset.mem_image.mp himg
        unfold cxOf at hf
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hf
        rw [Finset.mem_filter, Finset.mem_range] at hs
        obtain ⟨heqMap, hbS⟩ := himgEq s hs.1 hs.2
        exact ⟨s, hs.1, hs.2, (mapPred_iff hbS).mpr (hfeq.symm.trans heqMap)⟩
    · obtain ⟨f', hf', hyf'⟩ := mem_vertices.mp hy
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf'
      obtain ⟨x, hxf, rfl⟩ := Finset.mem_map.mp hyf'
      have hxV : x ∈ (cxOf b M₁).biUnion id := mem_vertices.mpr ⟨f, hf, hxf⟩
      have hxb := cxOf_vertices_lt b M₁ x hxV
      change e x < b
      rw [he x hxV]
      exact hbound x hxb ((inVerts_iff hxb).mpr hxV)
  · rintro ⟨e, heq⟩
    let S := (cxOf b M₁).biUnion id
    have he_lt : ∀ x ∈ S, e x < b := by
      intro x hx
      obtain ⟨f, hf, hxf⟩ := mem_vertices.mp hx
      have hfe : f.map e ∈ cxOf b M₂ := by
        rw [heq]
        exact Finset.mem_image_of_mem _ hf
      exact cxOf_vertices_lt b M₂ (e x) (mem_vertices.mpr ⟨f.map e, hfe, Finset.mem_map_of_mem e hxf⟩)
    let g : ℕ → ℕ := fun x => if x ∈ S then e x else 0
    have hg : ∀ x < b, g x < b + 1 := by
      intro x _
      dsimp [g]
      split_ifs with hx
      · exact Nat.lt_succ_of_lt (he_lt x hx)
      · exact Nat.succ_pos b
    obtain ⟨G, hG, hdig⟩ := exists_encodeMap b g hg
    have heval : ∀ x ∈ S, evalMap b G x = e x := by
      intro x hx
      rw [hdig x (cxOf_vertices_lt b M₁ x hx)]
      simp [g, hx]
    refine ⟨G, hG, ?_, ?_, ?_⟩
    · intro x hxb hinv
      have hxS : x ∈ S := (inVerts_iff hxb).mp hinv
      rw [heval x hxS]
      exact he_lt x hxS
    · intro x₁ hx₁b x₂ hx₂b hinv₁ hinv₂ heqG
      have hx₁S : x₁ ∈ S := (inVerts_iff hx₁b).mp hinv₁
      have hx₂S : x₂ ∈ S := (inVerts_iff hx₂b).mp hinv₂
      rw [heval x₁ hx₁S, heval x₂ hx₂S] at heqG
      exact e.injective heqG
    · intro t ht
      have hiff : fsetOf b t ∈ cxOf b M₂ ↔ fsetOf b t ∈ (cxOf b M₁).image (Finset.map e) := by
        rw [heq]
      rw [mem_cxOf_fsetOf ht] at hiff
      refine hiff.trans ?_
      constructor
      · intro himg
        obtain ⟨f, hf, hfeq⟩ := Finset.mem_image.mp himg
        unfold cxOf at hf
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hf
        rw [Finset.mem_filter, Finset.mem_range] at hs
        have hmemS : ∀ x ∈ fsetOf b s, x ∈ S := fun x hx =>
          mem_vertices.mpr ⟨fsetOf b s, (mem_cxOf_fsetOf hs.1).mpr hs.2, hx⟩
        have hbS : ∀ x ∈ fsetOf b s, evalMap b G x < b := fun x hx => by
          rw [heval x (hmemS x hx)]
          exact he_lt x (hmemS x hx)
        have hmapEq : (fsetOf b s).map e = (fsetOf b s).image (evalMap b G) := by
          rw [Finset.map_eq_image]
          exact Finset.image_congr fun x hx => (heval x (hmemS x hx)).symm
        exact ⟨s, hs.1, hs.2, (mapPred_iff hbS).mpr (hfeq.symm.trans hmapEq)⟩
      · rintro ⟨s, hs, hMs, hmp⟩
        have hmemS : ∀ x ∈ fsetOf b s, x ∈ S := fun x hx =>
          mem_vertices.mpr ⟨fsetOf b s, (mem_cxOf_fsetOf hs).mpr hMs, hx⟩
        have hbS : ∀ x ∈ fsetOf b s, evalMap b G x < b := fun x hx => by
          rw [heval x (hmemS x hx)]
          exact he_lt x (hmemS x hx)
        have hmapEq : (fsetOf b s).map e = (fsetOf b s).image (evalMap b G) := by
          rw [Finset.map_eq_image]
          exact Finset.image_congr fun x hx => (heval x (hmemS x hx)).symm
        have hft := (mapPred_iff hbS).mp hmp
        exact Finset.mem_image.mpr ⟨fsetOf b s, (mem_cxOf_fsetOf hs).mpr hMs,
          hmapEq.trans hft.symm⟩

-- Endpoint predicates
private def initPred (L : List (List ℕ)) (b M : ℕ) : Prop :=
  ∀ s < 2 ^ b,
    hasBit M s ↔
    ∃ l ∈ L, ∀ x < b, (hasBit s x ↔ ∃ y ∈ l, (vertsL L).idxOf y = x)

private instance (L : List (List ℕ)) (b : ℕ) : DecidablePred (initPred L b) :=
  fun _ => inferInstanceAs (Decidable (∀ s < 2 ^ b, _))

private lemma initPred_primrec :
    PrimrecPred fun p : (List (List ℕ) × ℕ) × ℕ => initPred p.1.1 p.1.2 p.2 := by
  have p2b : Primrec fun p : (List (List ℕ) × ℕ) × ℕ => 2 ^ p.1.2 :=
    nat_pow_primrec.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst)
  have idD := Primrec.id (α := ((List (List ℕ) × ℕ) × ℕ) × ℕ)
  have d1 := Primrec.fst.comp idD
  have ds := Primrec.snd.comp idD
  have dL := Primrec.fst.comp (Primrec.fst.comp d1)
  have db := Primrec.snd.comp (Primrec.fst.comp d1)
  have dM := Primrec.snd.comp d1
  have idE := Primrec.id (α := (((List (List ℕ) × ℕ) × ℕ) × ℕ) × List ℕ)
  have e1 := Primrec.fst.comp idE
  have el := Primrec.snd.comp idE
  have eL := dL.comp e1
  have eb := db.comp e1
  have es := ds.comp e1
  have idF := Primrec.id (α := ((((List (List ℕ) × ℕ) × ℕ) × ℕ) × List ℕ) × ℕ)
  have f1 := Primrec.fst.comp idF
  have fx := Primrec.snd.comp idF
  have fL := eL.comp f1
  have fs := es.comp f1
  have fl := el.comp f1
  have idG := Primrec.id (α := (((((List (List ℕ) × ℕ) × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ)
  have g1 := Primrec.fst.comp idG
  have gy := Primrec.snd.comp idG
  have gL := fL.comp g1
  have gx := fx.comp g1
  exact primrecPred_forall_lt p2b <|
    primrecPred_iff
      (hasBit_primrec.comp dM ds)
      (primrecPred_exists_mem dL <|
        primrecPred_forall_lt eb <|
          primrecPred_iff
            (hasBit_primrec.comp fs fx)
            (primrecPred_exists_mem fl
              (Primrec.eq.comp (Primrec.list_idxOf.comp gy (vertsL_primrec.comp gL)) gx)))

private def K₀ (L : List (List ℕ)) : Finset (Finset ℕ) :=
  (L.map (fun l => (l.map (vertsL L).idxOf).toFinset)).toFinset

private lemma mem_vertsL_iff {L : List (List ℕ)} {x : ℕ} :
    x ∈ vertsL L ↔ x ∈ (decode L).biUnion id := by
  unfold vertsL decode
  rw [mem_dedupL, List.mem_flatten, mem_vertices]
  constructor
  · rintro ⟨l, hl, hxl⟩
    exact ⟨l.toFinset, List.mem_toFinset.mpr (List.mem_map_of_mem hl), List.mem_toFinset.mpr hxl⟩
  · rintro ⟨f, hf, hxf⟩
    rw [List.mem_toFinset, List.mem_map] at hf
    obtain ⟨l, hl, rfl⟩ := hf
    exact ⟨l, hl, List.mem_toFinset.mp hxf⟩

private lemma vertsL_toFinset (L : List (List ℕ)) :
    (vertsL L).toFinset = (decode L).biUnion id := by
  ext x
  simp [mem_vertsL_iff]

private lemma vertsL_length (L : List (List ℕ)) :
    (vertsL L).length = ((decode L).biUnion id).card := by
  rw [← vertsL_toFinset]
  exact (List.toFinset_card_of_nodup (dedupL_nodup _)).symm

private lemma K₀_vertices_lt {L : List (List ℕ)} {b : ℕ} (hb : (vertsL L).length ≤ b) :
    ∀ x ∈ (K₀ L).biUnion id, x < b := by
  intro x hx
  obtain ⟨f, hf, hxf⟩ := mem_vertices.mp hx
  unfold K₀ at hf
  rw [List.mem_toFinset, List.mem_map] at hf
  obtain ⟨l, hl, rfl⟩ := hf
  rw [List.mem_toFinset, List.mem_map] at hxf
  obtain ⟨y, hyl, rfl⟩ := hxf
  have hyV : y ∈ vertsL L := by
    unfold vertsL
    rw [mem_dedupL, List.mem_flatten]
    exact ⟨l, hl, hyl⟩
  exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem hyV) hb

private lemma exists_perm_K₀ (L : List (List ℕ)) :
    ∃ i₀ : Equiv.Perm ℕ, (decode L).image (Finset.map i₀.toEmbedding) = K₀ L := by
  have hinj : ∀ x ∈ (decode L).biUnion id, ∀ y ∈ (decode L).biUnion id,
      (vertsL L).idxOf x = (vertsL L).idxOf y → x = y := by
    intro x hx y hy heq
    have hx' : x ∈ vertsL L := mem_vertsL_iff.mpr hx
    have hy' : y ∈ vertsL L := mem_vertsL_iff.mpr hy
    have h1 := List.getElem?_idxOf hx'
    have h2 := List.getElem?_idxOf hy'
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  obtain ⟨i₀, hi₀⟩ := extend_injOn ((decode L).biUnion id) (vertsL L).idxOf hinj
  refine ⟨i₀, ?_⟩
  unfold decode K₀
  ext g
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨f, ⟨l, hl, rfl⟩, rfl⟩
    refine ⟨l, hl, ?_⟩
    ext z
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.coe_toEmbedding]
    refine exists_congr fun y => and_congr_right fun hyl => ?_
    have hyV : y ∈ (decode L).biUnion id :=
      mem_vertices.mpr ⟨l.toFinset, List.mem_toFinset.mpr (List.mem_map_of_mem hl),
        List.mem_toFinset.mpr hyl⟩
    rw [hi₀ y hyV]
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l.toFinset, ⟨l, hl, rfl⟩, ?_⟩
    ext z
    simp only [Finset.mem_map, List.mem_toFinset, List.mem_map, Equiv.coe_toEmbedding]
    refine exists_congr fun y => and_congr_right fun hyl => ?_
    have hyV : y ∈ (decode L).biUnion id :=
      mem_vertices.mpr ⟨l.toFinset, List.mem_toFinset.mpr (List.mem_map_of_mem hl),
        List.mem_toFinset.mpr hyl⟩
    rw [hi₀ y hyV]

private lemma initPred_iff {L : List (List ℕ)} {b M : ℕ} (hb : (vertsL L).length ≤ b) :
    initPred L b M ↔ cxOf b M = K₀ L := by
  rw [cxOf_ext_iff (K₀_vertices_lt hb)]
  unfold initPred K₀
  refine forall₂_congr fun s _ => iff_congr Iff.rfl ?_
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨l, hl, h⟩
    refine ⟨l, hl, ?_⟩
    ext x
    by_cases hxb : x < b
    · simp only [mem_fsetOf, List.mem_toFinset, List.mem_map, hxb, true_and]
      exact (h x hxb).symm
    · have hns : x ∉ fsetOf b s := fun hm => hxb (mem_fsetOf.mp hm).1
      have hnl : x ∉ (l.map (vertsL L).idxOf).toFinset := by
        intro hm
        rw [List.mem_toFinset, List.mem_map] at hm
        obtain ⟨y, hyl, rfl⟩ := hm
        have hyV : y ∈ vertsL L := by
          unfold vertsL
          rw [mem_dedupL, List.mem_flatten]
          exact ⟨l, hl, hyl⟩
        exact hxb (lt_of_lt_of_le (List.idxOf_lt_length_of_mem hyV) hb)
      simp [hns, hnl]
  · rintro ⟨l, hl, heq⟩
    refine ⟨l, hl, fun x hxb => ?_⟩
    have hmem : x ∈ fsetOf b s ↔ x ∈ (l.map (vertsL L).idxOf).toFinset := by rw [← heq]
    simpa only [mem_fsetOf, List.mem_toFinset, List.mem_map, hxb, true_and] using hmem

private def goalPred (b M : ℕ) : Prop :=
  ∀ s < 2 ^ b,
    hasBit M s ↔ ∃ k < 6, ∀ x < b, (hasBit s x ↔ x < 6 ∧ x ≠ k)

private instance (b : ℕ) : DecidablePred (goalPred b) :=
  fun _ => inferInstanceAs (Decidable (∀ s < 2 ^ b, _))

private lemma goalPred_primrec : PrimrecPred fun p : ℕ × ℕ => goalPred p.1 p.2 := by
  have p2b : Primrec fun p : ℕ × ℕ => 2 ^ p.1 :=
    nat_pow_primrec.comp (Primrec.const 2) Primrec.fst
  have idD := Primrec.id (α := (ℕ × ℕ) × ℕ)
  have d1 := Primrec.fst.comp idD
  have ds := Primrec.snd.comp idD
  have db := Primrec.fst.comp d1
  have dM := Primrec.snd.comp d1
  have idE := Primrec.id (α := ((ℕ × ℕ) × ℕ) × ℕ)
  have e1 := Primrec.fst.comp idE
  have ek := Primrec.snd.comp idE
  have eb := db.comp e1
  have es := ds.comp e1
  have idF := Primrec.id (α := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ)
  have f1 := Primrec.fst.comp idF
  have fx := Primrec.snd.comp idF
  have fs := es.comp f1
  have fk := ek.comp f1
  exact primrecPred_forall_lt p2b <|
    primrecPred_iff
      (hasBit_primrec.comp dM ds)
      (primrecPred_exists_lt (Primrec.const 6) <|
        primrecPred_forall_lt eb <|
          primrecPred_iff
            (hasBit_primrec.comp fs fx)
            ((Primrec.nat_lt.comp fx (Primrec.const 6)).and (Primrec.eq.comp fx fk).not))

private lemma sphere4_vertices : (sphere 4).biUnion id = Finset.range 6 := by
  ext x
  rw [mem_vertices, Finset.mem_range]
  constructor
  · rintro ⟨f, hf, hxf⟩
    unfold sphere at hf
    exact Finset.mem_range.mp ((Finset.mem_powersetCard.mp hf).1 hxf)
  · intro hx
    refine ⟨(Finset.range 6).erase ((x + 1) % 6), ?_, ?_⟩
    · unfold sphere
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset _ _, ?_⟩
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))),
        Finset.card_range]
    · rw [Finset.mem_erase, Finset.mem_range]
      exact ⟨by omega, hx⟩

private lemma mem_sphere4_iff {f : Finset ℕ} :
    f ∈ sphere 4 ↔ ∃ k < 6, f = (Finset.range 6).erase k := by
  unfold sphere
  rw [Finset.mem_powersetCard]
  constructor
  · rintro ⟨hsub, hcard⟩
    have hlt : f.card < (Finset.range 6).card := by rw [hcard, Finset.card_range]; decide
    obtain ⟨k, hk6, hkf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨k, Finset.mem_range.mp hk6, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hxf
      exact Finset.mem_erase.mpr ⟨fun hEq => hkf (hEq ▸ hxf), hsub hxf⟩
    · rw [Finset.card_erase_of_mem hk6, Finset.card_range, hcard]
  · rintro ⟨k, hk, rfl⟩
    refine ⟨Finset.erase_subset _ _, ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hk), Finset.card_range]

private lemma goalPred_iff {b M : ℕ} (hb : 6 ≤ b) :
    goalPred b M ↔ cxOf b M = sphere 4 := by
  have hsph : ∀ x ∈ (sphere 4).biUnion id, x < b := by
    rw [sphere4_vertices]
    intro x hx
    exact lt_of_lt_of_le (Finset.mem_range.mp hx) hb
  rw [cxOf_ext_iff hsph]
  unfold goalPred
  refine forall₂_congr fun s _ => iff_congr Iff.rfl ?_
  rw [mem_sphere4_iff]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  constructor
  · intro h
    ext x
    by_cases hxb : x < b
    · simp only [mem_fsetOf, Finset.mem_erase, Finset.mem_range, hxb, true_and]
      exact (h x hxb).trans and_comm
    · have hns : x ∉ fsetOf b s := fun hm => hxb (mem_fsetOf.mp hm).1
      have hne : x ∉ (Finset.range 6).erase k := fun hm =>
        hxb (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_of_mem_erase hm)) hb)
      simp [hns, hne]
  · intro h x hxb
    have hmem : x ∈ fsetOf b s ↔ x ∈ (Finset.range 6).erase k := by rw [h]
    simpa only [mem_fsetOf, Finset.mem_erase, Finset.mem_range, hxb, true_and, and_comm] using hmem

-- Section 5: Finite graph BFS and main theorem
private def adjPred (b u v : ℕ) : Prop := pachnerPred b u v ∨ relabelPred b u v

private instance (b : ℕ) : DecidableRel (adjPred b) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private lemma adjPred_primrec : PrimrecPred fun p : (ℕ × ℕ) × ℕ => adjPred p.1.1 p.1.2 p.2 :=
  pachnerPred_primrec.or relabelPred_primrec

private def bfsStep (b : ℕ) (S : List ℕ) : List ℕ :=
  (List.range (2 ^ (2 ^ b))).filter
    (fun v => decide (v ∈ S ∨ ∃ u ∈ S, adjPred b u v ∨ adjPred b v u))

private lemma bfsStep_primrec : Primrec₂ bfsStep := by
  have pN : Primrec fun p : ℕ × List ℕ => 2 ^ (2 ^ p.1) :=
    nat_pow_primrec.comp (Primrec.const 2)
      (nat_pow_primrec.comp (Primrec.const 2) Primrec.fst)
  have idD := Primrec.id (α := (ℕ × List ℕ) × ℕ)
  have d1 := Primrec.fst.comp idD
  have dv := Primrec.snd.comp idD
  have db := Primrec.fst.comp d1
  have dS := Primrec.snd.comp d1
  have idE := Primrec.id (α := ((ℕ × List ℕ) × ℕ) × ℕ)
  have e1 := Primrec.fst.comp idE
  have eu := Primrec.snd.comp idE
  have eb := db.comp e1
  have ev := dv.comp e1
  have hmem : PrimrecPred fun d : (ℕ × List ℕ) × ℕ => d.2 ∈ d.1.2 :=
    (primrecPred_exists_mem dS (Primrec.eq.comp eu ev)).of_eq fun _ => by simp
  have hpred : PrimrecPred fun d : (ℕ × List ℕ) × ℕ =>
      d.2 ∈ d.1.2 ∨ ∃ u ∈ d.1.2, adjPred d.1.1 u d.2 ∨ adjPred d.1.1 d.2 u :=
    hmem.or <| primrecPred_exists_mem dS <|
      (adjPred_primrec.comp ((eb.pair eu).pair ev)).or
      (adjPred_primrec.comp ((eb.pair ev).pair eu))
  exact primrec_filter (Primrec.list_range.comp pN) hpred

private def initList (L : List (List ℕ)) (b : ℕ) : List ℕ :=
  (List.range (2 ^ (2 ^ b))).filter (fun M => decide (initPred L b M))

private lemma initList_primrec : Primrec₂ initList := by
  have pN : Primrec fun p : List (List ℕ) × ℕ => 2 ^ (2 ^ p.2) :=
    nat_pow_primrec.comp (Primrec.const 2)
      (nat_pow_primrec.comp (Primrec.const 2) Primrec.snd)
  exact primrec_filter (Primrec.list_range.comp pN) initPred_primrec

private def reachList (L : List (List ℕ)) (b : ℕ) : List ℕ :=
  (bfsStep b)^[2 ^ (2 ^ b)] (initList L b)

private lemma reachList_primrec : Primrec₂ reachList := by
  have pN : Primrec fun p : List (List ℕ) × ℕ => 2 ^ (2 ^ p.2) :=
    nat_pow_primrec.comp (Primrec.const 2)
      (nat_pow_primrec.comp (Primrec.const 2) Primrec.snd)
  exact Primrec.nat_iterate pN initList_primrec
    (bfsStep_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

private def testPred (p : List (List ℕ) × ℕ) : Prop :=
  (vertsL p.1).length ≤ p.2 ∧ 6 ≤ p.2 ∧ ∃ M ∈ reachList p.1 p.2, goalPred p.2 M

private instance : DecidablePred testPred :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private lemma testPred_primrec : PrimrecPred testPred := by
  have c1 : PrimrecPred fun p : List (List ℕ) × ℕ => (vertsL p.1).length ≤ p.2 :=
    Primrec.nat_le.comp (Primrec.list_length.comp (vertsL_primrec.comp Primrec.fst)) Primrec.snd
  have c2 : PrimrecPred fun p : List (List ℕ) × ℕ => 6 ≤ p.2 :=
    Primrec.nat_le.comp (Primrec.const 6) Primrec.snd
  have c3 : PrimrecPred fun p : List (List ℕ) × ℕ => ∃ M ∈ reachList p.1 p.2, goalPred p.2 M :=
    primrecPred_exists_mem reachList_primrec
      (goalPred_primrec.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  exact c1.and (c2.and c3)

private def adjB (b u v : ℕ) : Prop :=
  u < 2 ^ (2 ^ b) ∧ v < 2 ^ (2 ^ b) ∧ adjPred b u v

private def stepRel (b : ℕ) (A B : Finset (Finset ℕ)) : Prop :=
  (∀ x ∈ A.biUnion id, x < b) ∧ (∀ x ∈ B.biUnion id, x < b) ∧
    (PachnerMove 4 A B ∨ Relabel A B)

private lemma eqvGen_stepRel_iff {b M₀ M₁ : ℕ}
    (h₀ : M₀ < 2 ^ (2 ^ b)) (h₁ : M₁ < 2 ^ (2 ^ b)) :
    Relation.EqvGen (stepRel b) (cxOf b M₀) (cxOf b M₁) ↔
      Relation.EqvGen (adjB b) M₀ M₁ := by
  constructor
  · intro h
    suffices ∀ A B, Relation.EqvGen (stepRel b) A B →
        A = B ∨ (∃ u < 2 ^ (2 ^ b), ∃ v < 2 ^ (2 ^ b),
          A = cxOf b u ∧ B = cxOf b v ∧ Relation.EqvGen (adjB b) u v) by
      rcases this _ _ h with heq | ⟨u, hu, v, hv, hAu, hBv, huv⟩
      · exact cxOf_injOn h₀ h₁ heq ▸ Relation.EqvGen.refl M₀
      · rw [cxOf_injOn h₀ hu hAu, cxOf_injOn h₁ hv hBv]
        exact huv
    intro A B hAB
    induction hAB with
    | rel X Y hXY =>
      obtain ⟨hX, hY, hmv⟩ := hXY
      obtain ⟨u, hu, rfl⟩ := exists_cxOf_of_bounded hX
      obtain ⟨v, hv, rfl⟩ := exists_cxOf_of_bounded hY
      have hadj : adjPred b u v := by
        rcases hmv with hp | hr
        · exact Or.inl (pachnerPred_iff.mpr hp)
        · exact Or.inr (relabelPred_iff.mpr hr)
      exact Or.inr ⟨u, hu, v, hv, rfl, rfl, .rel u v ⟨hu, hv, hadj⟩⟩
    | refl X => exact Or.inl rfl
    | symm X Y _ ih =>
      rcases ih with rfl | ⟨u, hu, v, hv, hXu, hYv, huv⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨v, hv, u, hu, hYv, hXu, .symm u v huv⟩
    | trans X Z Y _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨u, hu, w₁, hw₁, hXu, hZw₁, huw₁⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨w₂, hw₂, v, hv, hZw₂, hYv, hw₂v⟩
        · exact Or.inr ⟨u, hu, w₁, hw₁, hXu, hZw₁, huw₁⟩
        · have hw : w₁ = w₂ := cxOf_injOn hw₁ hw₂ (hZw₁.symm.trans hZw₂)
          subst hw
          exact Or.inr ⟨u, hu, v, hv, hXu, hYv, .trans u w₁ v huw₁ hw₂v⟩
  · intro h
    clear h₀ h₁
    induction h with
    | rel u v huv =>
      obtain ⟨_, _, hadj⟩ := huv
      have hmv : PachnerMove 4 (cxOf b u) (cxOf b v) ∨ Relabel (cxOf b u) (cxOf b v) := by
        rcases hadj with hp | hr
        · exact Or.inl (pachnerPred_iff.mp hp)
        · exact Or.inr (relabelPred_iff.mp hr)
      exact .rel _ _ ⟨cxOf_vertices_lt b u, cxOf_vertices_lt b v, hmv⟩
    | refl u => exact .refl _
    | symm u v _ ih => exact .symm _ _ ih
    | trans u w v _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private lemma bfsStep_congr {b : ℕ} {S T : List ℕ} (h : S.toFinset = T.toFinset) :
    bfsStep b S = bfsStep b T := by
  have hmem : ∀ x, x ∈ S ↔ x ∈ T := fun x => by
    rw [← List.mem_toFinset, h, List.mem_toFinset]
  unfold bfsStep
  apply List.filter_congr
  intro v _
  apply decide_eq_decide.mpr
  exact or_congr (hmem v) (exists_congr fun u => and_congr_left fun _ => hmem u)

private lemma reachList_iff {L : List (List ℕ)} {b M₀ : ℕ}
    (hbL : (vertsL L).length ≤ b) (hM₀ : M₀ < 2 ^ (2 ^ b)) (hK₀ : cxOf b M₀ = K₀ L) :
    ∀ v, v ∈ reachList L b ↔ v < 2 ^ (2 ^ b) ∧ Relation.EqvGen (adjB b) M₀ v := by
  set N := 2 ^ (2 ^ b)
  let S : ℕ → List ℕ := fun k => (bfsStep b)^[k] (initList L b)
  have hS0 : ∀ v, v ∈ S 0 ↔ v = M₀ := by
    intro v
    dsimp [S]
    unfold initList
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hv, hinit⟩
      exact cxOf_injOn hv hM₀ (((initPred_iff hbL).mp hinit).trans hK₀.symm)
    · rintro rfl
      exact ⟨hM₀, (initPred_iff hbL).mpr hK₀⟩
  have hS_step : ∀ k, S (k + 1) = bfsStep b (S k) := fun k =>
    Function.iterate_succ_apply' (bfsStep b) k (initList L b)
  have hsound : ∀ k v, v ∈ S k → v < N ∧ Relation.EqvGen (adjB b) M₀ v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      rw [hS0] at hv
      rw [hv]
      exact ⟨hM₀, .refl M₀⟩
    | succ k ih =>
      intro v hv
      rw [hS_step] at hv
      unfold bfsStep at hv
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
      obtain ⟨hvN, hstep⟩ := hv
      refine ⟨hvN, ?_⟩
      rcases hstep with hvS | ⟨u, huS, hadj | hadj⟩
      · exact (ih v hvS).2
      · obtain ⟨huN, hM₀u⟩ := ih u huS
        exact .trans _ _ _ hM₀u (.rel u v ⟨huN, hvN, hadj⟩)
      · obtain ⟨huN, hM₀u⟩ := ih u huS
        exact .trans _ _ _ hM₀u (.symm v u (.rel v u ⟨hvN, huN, hadj⟩))
  have hmono : ∀ k, (S k).toFinset ⊆ (S (k + 1)).toFinset := by
    intro k v hv
    rw [List.mem_toFinset] at hv ⊢
    rw [hS_step]
    unfold bfsStep
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨(hsound k v hv).1, Or.inl hv⟩
  have hM₀_in : ∀ k, M₀ ∈ S k := by
    intro k
    induction k with
    | zero => exact (hS0 M₀).mpr rfl
    | succ k ih =>
      exact List.mem_toFinset.mp (hmono k (List.mem_toFinset.mpr ih))
  have hstab : (S N).toFinset = (S (N + 1)).toFinset := by
    by_contra hne
    have hneq_all : ∀ k < N, (S k).toFinset ≠ (S (k + 1)).toFinset := by
      intro k hk heq
      have hshift : ∀ m, (S (k + m)).toFinset = (S (k + m + 1)).toFinset := by
        intro m
        induction m with
        | zero => simpa using heq
        | succ m ihm =>
          have h1 : S (k + (m + 1)) = bfsStep b (S (k + m)) := by
            rw [← add_assoc, hS_step]
          have h2 : S (k + (m + 1) + 1) = bfsStep b (S (k + m + 1)) := by
            rw [← add_assoc, hS_step]
          rw [h1, h2, bfsStep_congr ihm]
      have hN := hshift (N - k)
      rw [Nat.add_sub_of_le (Nat.le_of_lt hk)] at hN
      exact hne hN
    have hcard_grow : ∀ j ≤ N, 1 + j ≤ (S j).toFinset.card := by
      intro j
      induction j with
      | zero =>
        intro _
        exact Finset.card_pos.mpr ⟨M₀, List.mem_toFinset.mpr (hM₀_in 0)⟩
      | succ j ih =>
        intro hj
        have hjlt : j < N := Nat.lt_of_succ_le hj
        have hss : (S j).toFinset ⊂ (S (j + 1)).toFinset :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hmono j, hneq_all j hjlt⟩
        have hlt := Finset.card_lt_card hss
        have hprev := ih (Nat.le_of_lt hjlt)
        omega
    have hSN_sub : (S N).toFinset ⊆ Finset.range N := by
      intro v hv
      exact Finset.mem_range.mpr (hsound N v (List.mem_toFinset.mp hv)).1
    have hle := Finset.card_le_card hSN_sub
    rw [Finset.card_range] at hle
    have hge := hcard_grow N (le_refl N)
    omega
  have hclosed : ∀ u v, Relation.EqvGen (adjB b) u v → (u ∈ S N ↔ v ∈ S N) := by
    intro u v huv
    induction huv with
    | rel x y hxy =>
      obtain ⟨hxN, hyN, hadj⟩ := hxy
      constructor
      · intro hxS
        have hyS1 : y ∈ S (N + 1) := by
          rw [hS_step]
          unfold bfsStep
          rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨hyN, Or.inr ⟨x, hxS, Or.inl hadj⟩⟩
        exact List.mem_toFinset.mp (hstab ▸ List.mem_toFinset.mpr hyS1)
      · intro hyS
        have hxS1 : x ∈ S (N + 1) := by
          rw [hS_step]
          unfold bfsStep
          rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨hxN, Or.inr ⟨y, hyS, Or.inr hadj⟩⟩
        exact List.mem_toFinset.mp (hstab ▸ List.mem_toFinset.mpr hxS1)
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  intro v
  change v ∈ S N ↔ _
  constructor
  · exact hsound N v
  · rintro ⟨_, hEqv⟩
    exact (hclosed M₀ v hEqv).mp (hM₀_in N)

end Proof

theorem OMA.solution : OMA.R_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial_R1.H2 := by
  open OMA.S_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial in
  open OMA.R_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial_R1 in
  refine ⟨fun p => decide (testPred p), testPred_primrec.decide.to_comp, ?_⟩
  intro L b
  rw [decide_eq_true_eq]
  unfold testPred
  constructor
  · rintro ⟨hbL, hb6, M, hMreach, hMgoal⟩
    obtain ⟨i₀, hi₀⟩ := exists_perm_K₀ L
    have hi₀_lt : ∀ x ∈ ((decode L).image (Finset.map i₀.toEmbedding)).biUnion id, x < b := by
      rw [hi₀]
      exact K₀_vertices_lt hbL
    have hj₀_map : (sphere 4).image (Finset.map (Equiv.refl ℕ).toEmbedding) = sphere 4 := by
      have h : Finset.map (Equiv.refl ℕ).toEmbedding = id := by
        funext f
        simp
      rw [h, Finset.image_id]
    have hj₀_lt : ∀ x ∈ ((sphere 4).image (Finset.map (Equiv.refl ℕ).toEmbedding)).biUnion id,
        x < b := by
      rw [hj₀_map, sphere4_vertices]
      intro x hx
      exact lt_of_lt_of_le (Finset.mem_range.mp hx) hb6
    obtain ⟨M₀, hM₀, hK₀⟩ := exists_cxOf_of_bounded (K₀_vertices_lt hbL)
    obtain ⟨hMN, hEqvB⟩ := (reachList_iff hbL hM₀ hK₀ M).mp hMreach
    have hM_sph : cxOf b M = sphere 4 := (goalPred_iff hb6).mp hMgoal
    have hEqvStep := (eqvGen_stepRel_iff hM₀ hMN).mpr hEqvB
    rw [hK₀, hM_sph] at hEqvStep
    refine ⟨i₀, Equiv.refl ℕ, hi₀_lt, hj₀_lt, ?_⟩
    rw [hi₀, hj₀_map]
    exact hEqvStep
  · rintro ⟨i, j, hi, hj, hEqv⟩
    have hbL : (vertsL L).length ≤ b := by
      rw [vertsL_length]
      have hsub : ((decode L).biUnion id).map i.toEmbedding ⊆ Finset.range b := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        obtain ⟨f, hf, hxf⟩ := mem_vertices.mp hx
        refine Finset.mem_range.mpr (hi (i x) (mem_vertices.mpr
          ⟨f.map i.toEmbedding, Finset.mem_image_of_mem _ hf, Finset.mem_map_of_mem _ hxf⟩))
      have hcard := Finset.card_le_card hsub
      simpa using hcard
    have hb6 : 6 ≤ b := by
      have hsub : ((sphere 4).biUnion id).map j.toEmbedding ⊆ Finset.range b := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        obtain ⟨f, hf, hxf⟩ := mem_vertices.mp hx
        refine Finset.mem_range.mpr (hj (j x) (mem_vertices.mpr
          ⟨f.map j.toEmbedding, Finset.mem_image_of_mem _ hf, Finset.mem_map_of_mem _ hxf⟩))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_map, sphere4_vertices, Finset.card_range, Finset.card_range] at hcard
      exact hcard
    obtain ⟨i₀, hi₀⟩ := exists_perm_K₀ L
    have hi₀_lt : ∀ x ∈ ((decode L).image (Finset.map i₀.toEmbedding)).biUnion id, x < b := by
      rw [hi₀]
      exact K₀_vertices_lt hbL
    have hj₀_map : (sphere 4).image (Finset.map (Equiv.refl ℕ).toEmbedding) = sphere 4 := by
      have h : Finset.map (Equiv.refl ℕ).toEmbedding = id := by
        funext f
        simp
      rw [h, Finset.image_id]
    have hj₀_lt : ∀ x ∈ ((sphere 4).image (Finset.map (Equiv.refl ℕ).toEmbedding)).biUnion id,
        x < b := by
      rw [hj₀_map, sphere4_vertices]
      intro x hx
      exact lt_of_lt_of_le (Finset.mem_range.mp hx) hb6
    have hEqv₀ : Relation.EqvGen (stepRel b) (K₀ L) (sphere 4) := by
      rw [← hi₀, ← hj₀_map]
      exact .trans _ _ _ (change_names hi₀_lt hi) (.trans _ _ _ hEqv (change_names hj hj₀_lt))
    obtain ⟨M₀, hM₀, hK₀⟩ := exists_cxOf_of_bounded (K₀_vertices_lt hbL)
    have hsph_lt : ∀ x ∈ (sphere 4).biUnion id, x < b := by
      rw [sphere4_vertices]
      intro x hx
      exact lt_of_lt_of_le (Finset.mem_range.mp hx) hb6
    obtain ⟨M₁, hM₁, hM₁_sph⟩ := exists_cxOf_of_bounded hsph_lt
    rw [← hK₀, ← hM₁_sph] at hEqv₀
    have hEqvB := (eqvGen_stepRel_iff hM₀ hM₁).mp hEqv₀
    have hM₁_reach := (reachList_iff hbL hM₀ hK₀ M₁).mpr ⟨hM₁, hEqvB⟩
    exact ⟨hbL, hb6, M₁, hM₁_reach, (goalPred_iff hb6).mpr hM₁_sph⟩
