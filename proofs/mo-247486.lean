import OMAStatements.S_mo_247486
import Mathlib

-- Problem: mo-247486
-- Upstream: https://mathoverflow.net/questions/247486
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)




namespace OMA.Aux_mo_247486
open OMA.S_mo_247486
open scoped Pointwise BigOperators
noncomputable section

variable {G : Type*} [Group G] (H : Subgroup G)
abbrev q0 := Set.Icc H (⊤ : Subgroup G)
abbrev q1 := BoundedCosetPoset H

def q2 : q1 H := ⟨∅, Or.inl rfl⟩
def q3 (K : q0 H) (g : G) : q1 H :=
  ⟨MulOpposite.op g • (K.val : Set G), Or.inr ⟨K.val, K.property.1, g, rfl⟩⟩
def q4 : q1 H := q3 H ⟨⊤, le_top, le_rfl⟩ 1

lemma q5 (K : q0 H) (g x : G) : x ∈ (q3 H K g).val ↔ x * g⁻¹ ∈ K.val := by
  change x ∈ MulOpposite.op g • (K.val : Set G) ↔ _
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulOpposite.smul_eq_mul_unop, mul_assoc] using hy
  · intro hx
    refine ⟨x * g⁻¹, hx, ?_⟩
    simp [MulOpposite.smul_eq_mul_unop, mul_assoc]

lemma q6 (K : q0 H) (g : G) : g ∈ (q3 H K g).val := by
  simp [q5]

lemma q7 (K : q0 H) (g x : G) (hx : x ∈ (q3 H K g).val) :
    q3 H K x = q3 H K g := by
  apply Subtype.ext
  ext y
  simp only [q5] at hx ⊢
  constructor
  · intro hy
    simpa [mul_assoc] using K.val.mul_mem hy hx
  · intro hy
    have hh := K.val.mul_mem hy (K.val.inv_mem hx)
    simpa [mul_assoc] using hh

lemma q8 (K L : q0 H) (g : G) : q3 H K g ≤ q3 H L g ↔ K ≤ L := by
  constructor
  · intro h k hk
    have hm : k * g ∈ (q3 H K g).val := by simpa [q5, mul_assoc] using hk
    have hn : k * g ∈ (q3 H L g).val := h hm
    simpa [q5, mul_assoc] using hn
  · intro h x hx
    exact (q5 H L g x).2 (h ((q5 H K g x).1 hx))

lemma q9 (K L : q0 H) (g : G) (h : q3 H K g = q3 H L g) : K = L :=
  le_antisymm ((q8 H K L g).1 h.le) ((q8 H L K g).1 h.ge)

lemma q10 (p : q1 H) : p = q2 H ∨ ∃ K : q0 H, ∃ g : G, p = q3 H K g := by
  rcases p.property with h | ⟨K, hK, g, h⟩
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr ⟨⟨K, hK, le_top⟩, g, Subtype.ext h⟩

lemma q11 (p : q1 H) : q2 H ≤ p := Set.empty_subset _
lemma q12 (p : q1 H) : p ≤ q4 H := by
  intro x hx
  simp [q4, q5]

lemma q13 (K : q0 H) (g : G) : q3 H K g ≠ q2 H := by
  intro h
  have hm := q6 H K g
  rw [h] at hm
  exact hm

lemma q14 (p : q1 H) (g : G) (hg : g ∈ p.val) : ∃ K : q0 H, p = q3 H K g := by
  rcases q10 H p with h | ⟨K, x, h⟩
  · rw [h] at hg
    exact False.elim hg
  · rw [h] at hg
    exact ⟨K, h.trans (q7 H K x g hg).symm⟩

lemma q15 (K L : q0 H) (g x : G) (h : q3 H K g = q3 H L x) : K = L := by
  have hm : g ∈ (q3 H L x).val := h ▸ q6 H K g
  exact q9 H K L g (h.trans (q7 H L x g hm).symm)

variable (e : q0 H ≃o Finset (Fin 2))

def q16 (p : q1 H) : ℕ :=
  if h : p = q2 H then 0 else
  (e (Classical.choose (Or.resolve_left (q10 H p) h))).card + 1

lemma q17 : q16 H e (q2 H) = 0 := by simp [q16]
lemma q18 (K : q0 H) (g : G) : q16 H e (q3 H K g) = (e K).card + 1 := by
  rw [q16, dif_neg (q13 H K g)]
  congr 2
  obtain ⟨x, hx⟩ := Classical.choose_spec (Or.resolve_left (q10 H (q3 H K g)) (q13 H K g))
  exact congrArg e (q15 H _ _ _ _ hx.symm)

lemma q19 : e ⟨H, le_rfl, le_top⟩ = ∅ := by
  apply le_antisymm _ (Finset.empty_subset _)
  rw [← e.apply_symm_apply ∅, e.le_iff_le]
  exact (e.symm ∅).property.1

lemma q20 : e ⟨⊤, le_top, le_rfl⟩ = Finset.univ := by
  apply le_antisymm (Finset.subset_univ _) _
  rw [← e.apply_symm_apply Finset.univ, e.le_iff_le]
  exact (e.symm Finset.univ).property.2

lemma q21 : q16 H e (q4 H) = 3 := by
  rw [q4, q18, q20, Finset.card_fin]

lemma q22 (p : q1 H) : q16 H e p ≤ 3 := by
  rcases q10 H p with rfl | ⟨K,g,rfl⟩
  · simp [q17]
  · rw [q18]
    have := Finset.card_le_univ (e K)
    simp at this
    omega

lemma q23 : StrictMono (q16 H e) := by
  intro p q hpq
  rcases q10 H p with rfl | ⟨K,g,rfl⟩
  · rcases q10 H q with rfl | ⟨L,x,rfl⟩
    · exact False.elim (lt_irrefl _ hpq)
    · simp [q17, q18]
  · have hm : g ∈ q.val := hpq.le (q6 H K g)
    obtain ⟨L,rfl⟩ := q14 H q g hm
    have hKL : K < L := by
      refine lt_of_le_of_ne ((q8 H K L g).1 hpq.le) ?_
      intro he
      exact hpq.ne (congrArg (fun T => q3 H T g) he)
    rw [q18, q18]
    exact Nat.add_lt_add_right (Finset.card_lt_card (e.strictMono hKL)) _

lemma q24 (p : q1 H) (h : q16 H e p = 0) : p = q2 H := by
  by_contra hn
  have := q23 H e (lt_of_le_of_ne (q11 H p) (Ne.symm hn))
  rw [q17, h] at this
  omega

lemma q25 (p : q1 H) (h : q16 H e p = 3) : p = q4 H := by
  by_contra hn
  have := q23 H e (lt_of_le_of_ne (q12 H p) hn)
  rw [q21, h] at this
  omega

def q26 : q0 H := ⟨H, le_rfl, le_top⟩
def q27 : q0 H := ⟨⊤, le_top, le_rfl⟩

lemma q28 (p q : q1 H) (hpq : p < q)
    (hgap : q16 H e p + 1 < q16 H e q) : ∃ r : q1 H, p < r ∧ r < q := by
  rcases q10 H p with rfl | ⟨K,g,rfl⟩
  · rcases q10 H q with rfl | ⟨L,g,rfl⟩
    · exact False.elim (lt_irrefl _ hpq)
    · refine ⟨q3 H (q26 H) g, lt_of_le_of_ne (q11 H _) (Ne.symm (q13 H _ _)), ?_⟩
      apply lt_of_le_of_ne ((q8 H _ _ _).2 L.property.1)
      intro he
      have hr := congrArg (q16 H e) he
      rw [q18, q18, q26, q19] at hr
      rw [q17, q18] at hgap
      simp only [Finset.card_empty, Nat.zero_add] at hr
      omega
  · obtain ⟨L,rfl⟩ := q14 H q g (hpq.le (q6 H K g))
    have hKL : e K ⊆ e L := e.monotone ((q8 H K L g).1 hpq.le)
    rw [q18, q18] at hgap
    classical
    obtain ⟨a, haL, haK⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (e K).card < (e L).card by omega)
    let M := insert a (e K)
    have hKM : e K ⊆ M := Finset.subset_insert _ _
    have hML : M ⊆ e L := Finset.insert_subset_iff.2 ⟨haL, hKL⟩
    have hcM : M.card = (e K).card + 1 := Finset.card_insert_of_notMem haK
    have h₁ : e K < M := lt_of_le_of_ne hKM (by intro he; rw [← he] at hcM; omega)
    have h₂ : M < e L := lt_of_le_of_ne hML (by intro he; rw [he] at hcM; omega)
    refine ⟨q3 H (e.symm M) g, ?_, ?_⟩
    · apply lt_of_le_of_ne ((q8 H _ _ _).2 (by simpa using e.symm.monotone h₁.le))
      intro he
      have := congrArg e (q9 H _ _ _ he)
      simp at this
      exact h₁.ne this
    · apply lt_of_le_of_ne ((q8 H _ _ _).2 (by simpa using e.symm.monotone h₂.le))
      intro he
      have := congrArg e (q9 H _ _ _ he)
      simp at this
      exact h₂.ne this

lemma q29 {s : Set (q1 H)} (hs : IsMaxChain (· ≤ ·) s)
    (p : q1 H) (hp : ∀ q ∈ s, p ≤ q ∨ q ≤ p) : p ∈ s := by
  have he := hs.2 (hs.1.insert (fun q hq _ => hp q hq)) (Set.subset_insert p s)
  rw [he]
  exact Set.mem_insert _ _

lemma q30 (e : q0 H ≃o Finset (Fin 2)) [Finite G] (s : Set (q1 H)) (hs : IsMaxChain (· ≤ ·) s) :
    Nat.card s = 4 := by
  have hlo : q2 H ∈ s := q29 H hs _ (fun q _ => Or.inl (q11 H q))
  have hhi : q4 H ∈ s := q29 H hs _ (fun q _ => Or.inr (q12 H q))
  let f : s → Fin 4 := fun x => ⟨q16 H e x.val, by have := q22 H e x.val; omega⟩
  have hfi : Function.Injective f := by
    intro a b hab
    have he : q16 H e a.val = q16 H e b.val := congrArg Fin.val hab
    apply Subtype.ext
    rcases hs.1.total a.property b.property with h | h
    · by_contra hn
      have := q23 H e (lt_of_le_of_ne h hn)
      omega
    · by_contra hn
      have := q23 H e (lt_of_le_of_ne h (Ne.symm hn))
      omega
  have hfs : Function.Surjective f := by
    intro i
    by_contra hn
    have hmissing (p : q1 H) (hp : p ∈ s) : q16 H e p ≠ i.val := by
      intro he
      exact hn ⟨⟨p,hp⟩, Fin.ext he⟩
    have hi0 : 0 < i.val := by have := hmissing _ hlo; rw [q17] at this; omega
    have hi3 : i.val < 3 := by have := hmissing _ hhi; rw [q21] at this; omega
    let lower := {p ∈ s | q16 H e p < i.val}
    let upper := {p ∈ s | i.val < q16 H e p}
    obtain ⟨a, ha⟩ := (Set.toFinite lower).exists_maximal (show lower.Nonempty from
      ⟨q2 H, hlo, by simpa [q17] using hi0⟩)
    obtain ⟨b, hb⟩ := (Set.toFinite upper).exists_minimal (show upper.Nonempty from
      ⟨q4 H, hhi, by simpa [q21] using hi3⟩)
    have haS : a ∈ s := ha.1.1
    have hbS : b ∈ s := hb.1.1
    have haR : q16 H e a < i.val := ha.1.2
    have hbR : i.val < q16 H e b := hb.1.2
    have hab : a < b := by
      rcases hs.1.total haS hbS with h | h
      · exact lt_of_le_of_ne h (by intro he; rw [he] at haR; omega)
      · have := (q23 H e).monotone h
        omega
    obtain ⟨r, har, hrb⟩ := q28 H e a b hab (by omega)
    have hrS : r ∈ s := q29 H hs r (by
      intro q hq
      rcases lt_or_gt_of_ne (hmissing q hq) with hqR | hqR
      · right
        apply le_trans _ har.le
        rcases hs.1.total hq haS with h | h
        · exact h
        · exact ha.2 ⟨hq,hqR⟩ h
      · left
        apply le_trans hrb.le
        rcases hs.1.total hbS hq with h | h
        · exact h
        · exact hb.2 ⟨hq,hqR⟩ h)
    rcases lt_or_gt_of_ne (hmissing r hrS) with hrR | hrR
    · exact har.not_ge (ha.2 ⟨hrS,hrR⟩ har.le)
    · exact hrb.not_ge (hb.2 ⟨hrS,hrR⟩ hrb.le)
  simpa using Nat.card_eq_of_bijective f ⟨hfi,hfs⟩

section Chains
variable {Q : Type*} [PartialOrder Q]

def q31 : Fin 0 ↪o Q :=
  OrderEmbedding.ofStrictMono Fin.elim0 (by intro a; exact Fin.elim0 a)

def q32 (x : Q) : Fin 1 ↪o Q :=
  OrderEmbedding.ofStrictMono (fun _ => x) (by intro a b h; exact False.elim (by omega))

def q33 (x y : Q) (h : x < y) : Fin 2 ↪o Q :=
  OrderEmbedding.ofStrictMono (Fin.cases x (fun _ => y)) (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Fin.cases]
    exact h)

lemma q34 (c : Fin 0 ↪o Q) : c = q31 := by
  ext i
  exact Fin.elim0 i

lemma q35 (c : Fin 1 ↪o Q) : c = q32 (c 0) := by
  ext i
  rw [Fin.eq_zero i]
  rfl

def q36 (x : Q) : OrderChains Q 1 := Finsupp.single (q32 x) 1

lemma q37 (x : Q) (a : ℂ) :
    orderBoundary Q 0 (Finsupp.single (q32 x) a) = Finsupp.single q31 a := by
  rw [orderBoundary, Finsupp.linearCombination_single, Fin.sum_univ_one]
  rw [q34 ((Fin.succAboveOrderEmb (0 : Fin 1)).trans (q32 x))]
  simp

lemma q38 (x y : Q) (h : x < y) :
    orderBoundary Q 1 (Finsupp.single (q33 x y h) 1) = q36 y - q36 x := by
  rw [orderBoundary, Finsupp.linearCombination_single, Fin.sum_univ_two, one_smul]
  have h₀ : (Fin.succAboveOrderEmb (0 : Fin 2)).trans (q33 x y h) = q32 y := by
    ext i
    rw [Fin.eq_zero i]
    rfl
  have h₁ : (Fin.succAboveOrderEmb (1 : Fin 2)).trans (q33 x y h) = q32 x := by
    ext i
    rw [Fin.eq_zero i]
    rfl
  rw [h₀, h₁]
  simp [q36, sub_eq_add_neg]

lemma q39 (x : Q) (z : OrderChains Q 0) :
    ∃ w : OrderChains Q 1, orderBoundary Q 0 w = z := by
  refine ⟨Finsupp.single (q32 x) (z q31), ?_⟩
  rw [q37]
  ext c
  rw [q34 c]
  simp

lemma q40 (x y : Q) (h : x ≤ y) :
    q36 y - q36 x ∈ (orderBoundary Q 1).range := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact ⟨Finsupp.single (q33 x y h) 1, q38 x y h⟩
  · simp

lemma q41 {x y z : Q}
    (h₁ : q36 y - q36 x ∈ (orderBoundary Q 1).range)
    (h₂ : q36 z - q36 y ∈ (orderBoundary Q 1).range) :
    q36 z - q36 x ∈ (orderBoundary Q 1).range := by
  have h := (orderBoundary Q 1).range.add_mem h₁ h₂
  convert h using 1
  abel

lemma q42 {x y : Q} (h : q36 y - q36 x ∈ (orderBoundary Q 1).range) :
    q36 x - q36 y ∈ (orderBoundary Q 1).range := by
  simpa [neg_sub] using (orderBoundary Q 1).range.neg_mem h

lemma q43 (b : Q) (hb : ∀ x : Q, q36 x - q36 b ∈ (orderBoundary Q 1).range)
    (z : OrderChains Q 1) (hz : IsCycle 1 z) :
    ∃ w : OrderChains Q 2, orderBoundary Q 1 w = z := by
  have key : z - (orderBoundary Q 0 z) q31 • q36 b ∈ (orderBoundary Q 1).range := by
    clear hz
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      have h := (orderBoundary Q 1).range.add_mem hf hg
      convert h using 1
      simp only [map_add, Finsupp.add_apply, add_smul]
      abel
    | single c a =>
      rw [q35 c, q37, Finsupp.single_eq_same]
      have h := (orderBoundary Q 1).range.smul_mem a (hb (c 0))
      simpa [smul_sub, q36, Finsupp.smul_single] using h
  change orderBoundary Q 0 z = 0 at hz
  rw [hz] at key
  simpa using key

end Chains

abbrev q44 := Set.Ioo (q2 H) (q4 H)

lemma q45 (g : G) : q3 H (q27 H) g = q4 H := by
  apply Subtype.ext
  ext x
  simp [q5, q4, q27]

def q46 (K : q0 H) (hK : K ≠ q27 H) (g : G) : q44 H :=
  ⟨q3 H K g, lt_of_le_of_ne (q11 H _) (Ne.symm (q13 H K g)),
    lt_of_le_of_ne (q12 H _) (by
      intro he
      apply hK
      exact q15 H K (q27 H) g 1 he)⟩

lemma q47 (e : q0 H ≃o Finset (Fin 2)) : q26 H ≠ q27 H := by
  intro he
  have hh := congrArg e he
  rw [q26, q27, q19, q20] at hh
  have := congrArg Finset.card hh
  simp at this

def q48 (e : q0 H ≃o Finset (Fin 2)) (g : G) : q44 H :=
  q46 H (q26 H) (q47 H e) g

lemma q49 (K : q0 H) (hK : K ≠ q27 H) (g : G) :
    q48 H e g ≤ q46 H K hK g :=
  (q8 H _ _ _).2 K.property.1

def q50 (e : q0 H ≃o Finset (Fin 2)) (i : Fin 2) : q0 H := e.symm {i}

lemma q51 (e : q0 H ≃o Finset (Fin 2)) (i : Fin 2) :
    q50 H e i ≠ q27 H := by
  intro he
  have hh := congrArg e he
  rw [q50, e.apply_symm_apply, q27, q20] at hh
  have := congrArg Finset.card hh
  simp at this

lemma q52 (e : q0 H ≃o Finset (Fin 2)) :
    (q50 H e 0).val ⊔ (q50 H e 1).val = ⊤ := by
  let L : q0 H := ⟨(q50 H e 0).val ⊔ (q50 H e 1).val,
    le_trans (q50 H e 0).property.1 le_sup_left, le_top⟩
  have h₀ : q50 H e 0 ≤ L := le_sup_left
  have h₁ : q50 H e 1 ≤ L := le_sup_right
  have h₀' : (0 : Fin 2) ∈ e L := by
    have hh := e.monotone h₀
    rw [q50, e.apply_symm_apply] at hh
    exact hh (Finset.mem_singleton_self _)
  have h₁' : (1 : Fin 2) ∈ e L := by
    have hh := e.monotone h₁
    rw [q50, e.apply_symm_apply] at hh
    exact hh (Finset.mem_singleton_self _)
  have he : e L = e (q27 H) := by
    rw [q27, q20]
    ext i
    fin_cases i <;> simp_all
  exact congrArg Subtype.val (e.injective he)

lemma q53 (e : q0 H ≃o Finset (Fin 2)) (i : Fin 2) (a : G)
    (ha : a ∈ (q50 H e i).val) (g : G) :
    q36 (q48 H e (a*g)) - q36 (q48 H e g) ∈ (orderBoundary (q44 H) 1).range := by
  let K := q50 H e i
  let hK := q51 H e i
  have he : q46 H K hK (a*g) = q46 H K hK g := by
    apply Subtype.ext
    exact q7 H K g (a*g) (by simpa [q5, mul_assoc] using ha)
  have h₁ := q40 _ _ (q49 H e K hK g)
  have h₂ := q40 _ _ (q49 H e K hK (a*g))
  rw [he] at h₂
  exact q41 h₁ (q42 h₂)

lemma q54 (e : q0 H ≃o Finset (Fin 2)) (g : G) :
    q36 (q48 H e g) - q36 (q48 H e 1) ∈ (orderBoundary (q44 H) 1).range := by
  let S : Subgroup G :=
    { carrier := {a | ∀ x : G, q36 (q48 H e (a*x)) - q36 (q48 H e x) ∈
        (orderBoundary (q44 H) 1).range}
      one_mem' := by intro x; simp
      mul_mem' := by
        intro a b ha hb x
        simpa [mul_assoc] using q41 (hb x) (ha (b*x))
      inv_mem' := by
        intro a ha x
        have hh := q42 (ha (a⁻¹*x))
        simpa [← mul_assoc] using hh }
  have hS (i : Fin 2) : (q50 H e i).val ≤ S := by
    intro a ha x
    exact q53 H e i a ha x
  have htop : (⊤ : Subgroup G) ≤ S := by
    rw [← q52 H e]
    exact sup_le (hS 0) (hS 1)
  have hg : g ∈ S := htop (Subgroup.mem_top g)
  have hh := hg 1
  simpa using hh

lemma q55 (e : q0 H ≃o Finset (Fin 2)) (p : q44 H) :
    q36 p - q36 (q48 H e 1) ∈ (orderBoundary (q44 H) 1).range := by
  rcases q10 H p.val with he | ⟨K,g,he⟩
  · exact False.elim (p.property.1.ne he.symm)
  · have hK : K ≠ q27 H := by
      intro hk
      rw [hk, q45] at he
      exact p.property.2.ne he
    have hp : p = q46 H K hK g := Subtype.ext he
    rw [hp]
    exact q41 (q54 H e g) (q40 _ _ (q49 H e K hK g))

lemma q56 (e : q0 H ≃o Finset (Fin 2)) (x y : q1 H)
    (a b : Set.Ioo x y) (hab : a < b) : x = q2 H ∧ y = q4 H := by
  have h₁ := q23 H e a.property.1
  have h₂ := q23 H e (show a.val < b.val from hab)
  have h₃ := q23 H e b.property.2
  have h₄ := q22 H e y
  exact ⟨q24 H e x (by omega), q25 H e y (by omega)⟩

lemma q57 (e : q0 H ≃o Finset (Fin 2)) (x y : q1 H) (n : ℕ)
    (hn : Nonempty (Fin (n + 1) ↪o Set.Ioo x y))
    (z : OrderChains (Set.Ioo x y) n) (hz : IsCycle n z) :
    ∃ w : OrderChains (Set.Ioo x y) (n + 1), orderBoundary (Set.Ioo x y) n w = z := by
  obtain ⟨c⟩ := hn
  cases n with
  | zero => exact q39 (c 0) z
  | succ n =>
    cases n with
    | zero =>
      obtain ⟨rfl, rfl⟩ := q56 H e x y (c 0) (c 1) (c.strictMono (by decide))
      exact q43 (q48 H e 1) (q55 H e) z hz
    | succ n =>
      let a := c ⟨0, by omega⟩
      let b := c ⟨1, by omega⟩
      let d := c ⟨2, by omega⟩
      have hab : a < b := c.strictMono (by change (0 : ℕ) < 1; decide)
      have hbd : b < d := c.strictMono (by change (1 : ℕ) < 2; decide)
      have h₁ := q23 H e a.property.1
      have h₂ := q23 H e (show a.val < b.val from hab)
      have h₃ := q23 H e (show b.val < d.val from hbd)
      have h₄ := q23 H e d.property.2
      have h₅ := q22 H e y
      omega

end
end OMA.Aux_mo_247486

open OMA.S_mo_247486 OMA.Aux_mo_247486 in
theorem OMA.solution : type_of% @OMA.S_mo_247486.main := by
  intro G _ _ H he
  obtain ⟨e⟩ := he
  refine ⟨⟨q2 H, q4 H, fun x => ⟨q11 H x, q12 H x⟩⟩, ⟨4, q30 H e⟩, ?_⟩
  intro x y _ n hn z hz
  exact q57 H e x y n hn z hz
