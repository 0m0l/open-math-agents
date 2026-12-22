import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H2_R1

/-! Finite assignment for the leaf-rich tail of Erdős 743.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Statement and reduction by @science-prince (#301402).
The product potential adapts the conditional-expectation argument of #318818. -/

open Finset
open scoped Classical

namespace LeafSchedule

variable {K Z : Type} [DecidableEq K] [DecidableEq Z]

lemma perfect [Nonempty Z] (A : Finset K) (B : Finset Z) (D : K → Z → Prop)
    (eq : A.card = B.card)
    (row : ∀ k ∈ A, 2 * (B.filter (D k)).card ≤ A.card)
    (col : ∀ z ∈ B, 2 * (A.filter fun k => D k z).card ≤ A.card) :
    ∃ f : K → Z, Set.InjOn f A ∧ A.image f = B ∧ ∀ k ∈ A, ¬ D k (f k) := by
  let N (k : A) := B.filter fun z => ¬ D k.val z
  have hall : ∀ S : Finset A, S.card ≤ (S.biUnion N).card := by
    intro S
    by_cases h : 2 * S.card ≤ A.card
    · by_cases he : S.Nonempty
      · obtain ⟨k, hk⟩ := he
        have sub : N k ⊆ S.biUnion N := fun z hz => mem_biUnion.mpr ⟨k, hk, hz⟩
        refine le_trans ?_ (card_le_card sub)
        have e := card_filter_add_card_filter_not (s := B) (D k.val)
        have r := row k.val k.property
        unfold N
        omega
      · simp [not_nonempty_iff_eq_empty.mp he]
    · have all : B ⊆ S.biUnion N := by
        intro z hz
        by_contra bad
        have inj : Function.Injective (fun k : A => k.val) := Subtype.val_injective
        have bound : S.card ≤ (A.filter fun k => D k z).card := by
          refine card_le_card_of_injOn Subtype.val ?_ inj.injOn
          intro k hk
          refine mem_filter.mpr ⟨k.property, ?_⟩
          by_contra good
          exact bad (mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨hz, good⟩⟩)
        have c := col z hz
        omega
      have s : S.card ≤ A.card := by simpa using card_le_univ S
      exact s.trans (eq.le.trans (card_le_card all))
  obtain ⟨g, gi, gm⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  let f (k : K) := if h : k ∈ A then g ⟨k,h⟩ else Classical.arbitrary Z
  have fi : Set.InjOn f A := by
    intro x hx y hy e
    have h : g ⟨x,hx⟩ = g ⟨y,hy⟩ := by simpa [f, show x ∈ A from hx, show y ∈ A from hy] using e
    exact congrArg Subtype.val (gi h)
  have good (k : K) (hk : k ∈ A) : f k ∈ B ∧ ¬ D k (f k) := by
    simpa [f, hk] using mem_filter.mp (gm ⟨k,hk⟩)
  refine ⟨f, fi, eq_of_subset_of_card_le ?_ ?_, fun k hk => (good k hk).2⟩
  · exact image_subset_iff.mpr fun k hk => (good k hk).1
  · rw [card_image_of_injOn fi, eq]

lemma plusOne {X : Type} [DecidableEq X] (S : Finset X) (D E P : X → Prop)
    (decomp : ∀ x, P x → D x ∨ E x)
    (one : ∀ x ∈ S, ∀ y ∈ S, E x → E y → x = y) :
    (S.filter P).card ≤ (S.filter D).card + 1 := by
  have sub : (S.filter P) ⊆ S.filter D ∪ S.filter E := by
    intro x hx
    obtain ⟨h, h'⟩ := mem_filter.mp hx
    rcases decomp x h' with d | e
    · exact mem_union_left _ (mem_filter.mpr ⟨h,d⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,e⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact card_le_one.mpr fun x hx y hy => one x (mem_filter.mp hx).1 y
    (mem_filter.mp hy).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2

def exclude (D : K → Z → Prop) (f : K → Z) (k : K) (z : Z) : Prop := D k z ∨ f k = z

lemma alternatives [Nonempty Z] (A : Finset K) (B : Finset Z) (eq : A.card = B.card)
    (q : ℕ) (D : K → Z → Prop)
    (row : ∀ k ∈ A, 2 * ((B.filter (D k)).card + q) ≤ A.card)
    (col : ∀ z ∈ B, 2 * ((A.filter fun k => D k z).card + q) ≤ A.card) :
    ∃ F : Fin q → K → Z,
      (∀ a, Set.InjOn (F a) A ∧ A.image (F a) = B ∧ ∀ k ∈ A, ¬ D k (F a k)) ∧
      ∀ k ∈ A, Function.Injective (fun a => F a k) := by
  induction q generalizing D with
  | zero =>
    exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun _ _ a => Fin.elim0 a⟩
  | succ q ih =>
    obtain ⟨f, fi, fm, fd⟩ := perfect A B D eq (fun k hk => by have := row k hk; omega)
      (fun z hz => by have := col z hz; omega)
    let E := exclude D f
    have r (k) (hk : k ∈ A) : 2 * ((B.filter (E k)).card + q) ≤ A.card := by
      have h := plusOne B (D k) (fun z => f k = z) (E k) (fun _ h => h) (fun _ _ _ _ x y => x.symm.trans y)
      have := row k hk
      omega
    have c (z) (hz : z ∈ B) : 2 * ((A.filter fun k => E k z).card + q) ≤ A.card := by
      have h := plusOne A (fun k => D k z) (fun k => f k = z) (fun k => E k z) (fun _ h => h)
        (fun _ hx _ hy x y => fi hx hy (x.trans y.symm))
      have := col z hz
      omega
    obtain ⟨F, hf, sep⟩ := ih E r c
    refine ⟨Fin.cons f F, ?_, ?_⟩
    · intro a
      cases a using Fin.cases with
      | zero => simpa using And.intro fi (And.intro fm fd)
      | succ a =>
        simp only [Fin.cons_succ]
        exact ⟨(hf a).1, (hf a).2.1, fun k hk d => (hf a).2.2 k hk (Or.inl d)⟩
    · intro k hk a b
      cases a using Fin.cases <;> cases b using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ]
      · exact fun _ => trivial
      · exact fun e => False.elim ((hf _).2.2 k hk (Or.inr e))
      · exact fun e => False.elim ((hf _).2.2 k hk (Or.inr e.symm))
      · exact fun e => congrArg Fin.succ (sep k hk e)

lemma sequential {X T : Type} [Nonempty X] [Fintype T] (n q L : ℕ) (hq : 0 < q)
    (p : ℕ → T → ℕ) (E : ℕ → X → T → Prop) (ok : ℕ → (ℕ → X) → Prop)
    (start : ∀ f, ok 0 f)
    (initial : (∑ t, ∏ j ∈ range n, (q + p j t)) < 2^L * q^n)
    (step : ∀ i < n, ∀ f, ok i f →
      (∀ t, ((range i).filter fun j => E j (f j) t).card < L) →
      ∃ x : Fin q → X, (∀ a, ok (i+1) (Function.update f i (x a))) ∧
        ∀ t, (univ.filter fun a => E i (x a) t).card ≤ p i t) :
    ∃ f, ok n f := by
  let count (i : ℕ) (f : ℕ → X) (t : T) := ((range i).filter fun j => E j (f j) t).card
  let factor (i : ℕ) (t : T) (j : ℕ) := if j < i then q else q + p j t
  let W (i : ℕ) (f : ℕ → X) (t : T) := 2 ^ count i f t * ∏ j ∈ range n, factor i t j
  have inv : ∀ i ≤ n, ∃ f, ok i f ∧ (∑ t, W i f t) < 2^L * q^n := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨fun _ => Classical.arbitrary X, start _, by simpa [W, count, factor] using initial⟩
    | succ i ih =>
      intro hi
      have lt : i < n := hi
      obtain ⟨f, hf, small⟩ := ih lt.le
      have safe (t : T) : count i f t < L := by
        by_contra! bad
        apply not_le.mpr small
        calc
          _ ≤ W i f t := by
            apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) bad)
            have h : (∏ _j ∈ range n, q) ≤ ∏ j ∈ range n, factor i t j := by
              apply prod_le_prod (by intros; omega)
              intro j _
              unfold factor
              split <;> omega
            simpa using h
          _ ≤ _ := single_le_sum (f := W i f) (fun _ _ => Nat.zero_le _) (mem_univ t)
      obtain ⟨x, hx, hp⟩ := step i lt f hf safe
      let F (a : Fin q) := Function.update f i (x a)
      have bound (t : T) : (∑ a, W (i+1) (F a) t) ≤ q * W i f t := by
        let R := ∏ j ∈ (range n).erase i, factor i t j
        let w := 2 ^ count i f t * R
        have same : (∏ j ∈ (range n).erase i, factor (i+1) t j) = R := by
          apply prod_congr rfl
          intro j hj
          have ne := (mem_erase.mp hj).1
          unfold factor
          split <;> split <;> first | rfl | omega
        have old : W i f t = (q + p i t) * w := by
          unfold W
          rw [← mul_prod_erase _ _ (mem_range.mpr lt), show factor i t i = q + p i t by simp [factor]]
          unfold w R
          ring
        have new (a : Fin q) :
            W (i+1) (F a) t = q * ((if E i (x a) t then w else 0) + w) := by
          have prev : count i (F a) t = count i f t := by
            unfold count
            congr 1
            exact filter_congr fun j hj => by
              simp only [F, Function.update_of_ne (mem_range.mp hj).ne]
          have inc : count (i+1) (F a) t =
              if E i (x a) t then count i f t + 1 else count i f t := by
            rw [← prev]
            unfold count
            rw [range_add_one, filter_insert, show F a i = x a from Function.update_self _ _ _]
            split <;> simp
          unfold W
          rw [← mul_prod_erase _ _ (mem_range.mpr lt), same, inc,
            show factor (i+1) t i = q by simp [factor]]
          unfold w
          split <;> ring
        rw [old, sum_congr rfl (fun a _ => new a), ← mul_sum, sum_add_distrib, ← sum_filter]
        simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
        rw [add_comm q (p i t), add_mul]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hp t)) _)
      have total : (∑ a, ∑ t, W (i+1) (F a) t) < q * (2^L * q^n) := by
        rw [sum_comm]
        refine lt_of_le_of_lt (sum_le_sum fun t _ => bound t) ?_
        rw [← mul_sum]
        exact Nat.mul_lt_mul_of_pos_left small hq
      have pick : ∃ a, (∑ t, W (i+1) (F a) t) < 2^L * q^n := by
        by_contra! hall
        exact (not_le.mpr total) (by simpa using sum_le_sum (s := univ) (fun a _ => hall a))
      obtain ⟨a, ha⟩ := pick
      exact ⟨F a, hx a, ha⟩
  obtain ⟨f,hf,_⟩ := inv n le_rfl
  exact ⟨f,hf⟩
end LeafSchedule
namespace LeafSchedule

lemma charge {X Y : Type} (S : Finset X) (T : Finset Y) (R : X → Y → Prop)
    (pay : ∀ x ∈ S, ∃ y ∈ T, R x y)
    (unique : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ T, R x y → R z y → x = z) :
    S.card ≤ T.card := by
  have aux (x : S) : ∃ y ∈ T, R x.val y := pay x.val x.property
  choose g hg hr using aux
  have inj : Function.Injective g := by
    intro x z e
    exact Subtype.ext (unique _ x.property _ z.property _ (hg x) (hr x) (e.symm ▸ hr z))
  rw [← card_attach (s := S)]
  exact card_le_card_of_injOn g (fun x _ => hg x) inj.injOn

variable {n : ℕ} {K : Type} [DecidableEq K]
  (M : ℕ → Finset K) (O : ℕ → Finset (Fin n)) (C : K → Finset (Fin n))

def valid (i : ℕ) (f : ℕ → K → Fin n) : Prop :=
  ∀ j < i, Set.InjOn (f j) (M j) ∧ (M j).image (f j) = O j ∧
    ∀ k ∈ M j, f j k ∉ C k ∧ ∀ h < j, k ∈ M h → f h k ≠ f j k

def ban (i : ℕ) (f : ℕ → K → Fin n) (k : K) (z : Fin n) : Prop :=
  z ∈ C k ∨ ∃ j < i, k ∈ M j ∧ f j k = z

def event (j : ℕ) (g : K → Fin n) (t : Fin n × (K ⊕ Fin n)) : Prop :=
  Sum.elim (fun k => j < t.1.val ∧ k ∈ M j ∧ g k ∈ O t.1.val)
    (fun z => j < t.1.val ∧ z ∈ O j ∧ ∃ k ∈ M j ∩ M t.1.val, g k = z) t.2

def price (j : ℕ) (t : Fin n × (K ⊕ Fin n)) : ℕ :=
  Sum.elim (fun k => if j < t.1.val ∧ k ∈ M j then (O j ∩ O t.1.val).card else 0)
    (fun z => if j < t.1.val ∧ z ∈ O j then (M j ∩ M t.1.val).card else 0) t.2

lemma before {i L : ℕ} (hi : i < n) (f : ℕ → K → Fin n) (hf : valid M O C i f)
    (safe : ∀ t, ((range i).filter fun j => event M O j (f j) t).card < L) :
    (∀ k ∈ M i, ((O i).filter (ban M C i f k)).card ≤ (O i ∩ C k).card + L) ∧
    (∀ z ∈ O i, ((M i).filter fun k => ban M C i f k z).card ≤
      ((M i).filter fun k => z ∈ C k).card + L) := by
  let T (x : K ⊕ Fin n) := (range i).filter fun j => event M O j (f j) (⟨i,hi⟩,x)
  constructor
  · intro k _
    let S := (O i).filter (ban M C i f k)
    have sub : O i ∩ C k ⊆ S := fun z hz =>
      mem_filter.mpr ⟨(mem_inter.mp hz).1, Or.inl (mem_inter.mp hz).2⟩
    have d : (S \ (O i ∩ C k)).card ≤ (T (.inl k)).card := by
      apply charge _ _ (fun z j => f j k = z)
      · intro z hz
        obtain ⟨h, no⟩ := mem_sdiff.mp hz
        obtain ⟨ho,hb⟩ := mem_filter.mp h
        rcases hb with bad | ⟨j,hj,hk,e⟩
        · exact False.elim (no (mem_inter.mpr ⟨ho,bad⟩))
        exact ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hj,hk,e.symm ▸ ho⟩,e⟩
      · exact fun _ _ _ _ _ _ x y => x.symm.trans y
    have h : (T (.inl k)).card < L := safe _
    have e := card_sdiff_add_card_eq_card sub
    change S.card ≤ _
    omega
  · intro z _
    let S := (M i).filter fun k => ban M C i f k z
    let P := (M i).filter fun k => z ∈ C k
    have sub : P ⊆ S := fun k hk =>
      mem_filter.mpr ⟨(mem_filter.mp hk).1, Or.inl (mem_filter.mp hk).2⟩
    have d : (S \ P).card ≤ (T (.inr z)).card := by
      apply charge _ _ (fun k j => k ∈ M j ∧ f j k = z)
      · intro k hk
        obtain ⟨h,no⟩ := mem_sdiff.mp hk
        obtain ⟨hm,hb⟩ := mem_filter.mp h
        rcases hb with bad | ⟨j,hj,hk',e⟩
        · exact False.elim (no (mem_filter.mpr ⟨hm,bad⟩))
        have hz : z ∈ O j := (hf j hj).2.1 ▸ mem_image.mpr ⟨k,hk',e⟩
        exact ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hj,hz,k,mem_inter.mpr ⟨hk',hm⟩,e⟩,hk',e⟩
      · intro x _ y _ j hj h1 h2
        exact (hf j (mem_range.mp (mem_filter.mp hj).1)).1 h1.1 h2.1 (h1.2.trans h2.2.symm)
    have h : (T (.inr z)).card < L := safe _
    have e := card_sdiff_add_card_eq_card sub
    change S.card ≤ P.card + L
    omega

lemma after {i q : ℕ} (F : Fin q → K → Fin n)
    (fm : ∀ a, (M i).image (F a) = O i)
    (sep : ∀ k ∈ M i, Function.Injective (fun a => F a k))
    (t : Fin n × (K ⊕ Fin n)) :
    (univ.filter fun a => event M O i (F a) t).card ≤ price M O i t := by
  rcases t with ⟨j,k | z⟩
  · by_cases h : i < j.val ∧ k ∈ M i
    · change _ ≤ if i < j.val ∧ k ∈ M i then (O i ∩ O j.val).card else 0
      rw [if_pos h]
      apply card_le_card_of_injOn (fun a => F a k) _ (sep k h.2).injOn
      intro a ha
      have hit : i < j.val ∧ k ∈ M i ∧ F a k ∈ O j.val := (mem_filter.mp ha).2
      exact mem_inter.mpr ⟨(fm a) ▸ mem_image_of_mem (F a) h.2, hit.2.2⟩
    · have empty : (univ.filter fun a => event M O i (F a) (j, .inl k)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have hit : i < j.val ∧ k ∈ M i ∧ F a k ∈ O j.val := (mem_filter.mp ha).2
        exact h ⟨hit.1,hit.2.1⟩
      rw [empty,card_empty]
      exact Nat.zero_le _
  · by_cases h : i < j.val ∧ z ∈ O i
    · change _ ≤ if i < j.val ∧ z ∈ O i then (M i ∩ M j.val).card else 0
      rw [if_pos h]
      apply charge _ _ (fun a k => F a k = z)
      · intro a ha
        have hit : i < j.val ∧ z ∈ O i ∧ ∃ k ∈ M i ∩ M j.val, F a k = z := (mem_filter.mp ha).2
        exact hit.2.2
      · exact fun a _ b _ k hk x y => sep k (mem_inter.mp hk).1 (x.trans y.symm)
    · have empty : (univ.filter fun a => event M O i (F a) (j, .inr z)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have hit : i < j.val ∧ z ∈ O i ∧ ∃ k ∈ M i ∩ M j.val, F a k = z := (mem_filter.mp ha).2
        exact h ⟨hit.1,hit.2.1⟩
      rw [empty,card_empty]
      exact Nat.zero_le _

omit [DecidableEq K] in
lemma extend {i : ℕ} {f : ℕ → K → Fin n} (hf : valid M O C i f)
    (g : K → Fin n) (hg : Set.InjOn g (M i) ∧ (M i).image g = O i ∧
      ∀ k ∈ M i, ¬ ban M C i f k (g k)) :
    valid M O C (i+1) (Function.update f i g) := by
  intro j hj
  rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | h
  · rw [Function.update_self]
    refine ⟨hg.1,hg.2.1,fun k hk => ⟨fun hc => hg.2.2 k hk (Or.inl hc),?_⟩⟩
    intro l hl hm
    rw [Function.update_of_ne hl.ne]
    exact fun e => hg.2.2 k hk (Or.inr ⟨l,hl,hm,e⟩)
  · rw [Function.update_of_ne h.ne]
    obtain ⟨a,b,c⟩ := hf j h
    refine ⟨a,b,fun k hk => ⟨(c k hk).1,?_⟩⟩
    intro l hl hm
    rw [Function.update_of_ne (hl.trans h).ne]
    exact (c k hk).2 l hl hm

end LeafSchedule
open LeafSchedule

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H2_R1.H2 := by
  intro n hn K inst dec M O C q L h
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨hq, eq, row, col, init⟩ := h
  have finish : ∃ f, valid M O C n f := by
    refine sequential n q L hq (price M O) (event M O) (valid M O C)
      (fun _ j hj => False.elim (Nat.not_lt_zero j hj)) init ?_
    intro i hi f hf safe
    obtain ⟨r,c⟩ := before M O C hi f hf safe
    obtain ⟨F,good,sep⟩ := alternatives (M i) (O i) (eq i hi) q (ban M C i f)
      (fun k hk => by have h1 := row i hi k hk; have h2 := r k hk; omega)
      (fun z hz => by have h1 := col i hi z hz; have h2 := c z hz; omega)
    exact ⟨F, fun a => extend M O C hf (F a) (good a),
      after M O (i := i) F (fun a => (good a).2.1) sep⟩
  obtain ⟨f,hf⟩ := finish
  exact ⟨f,fun i hi => ⟨(hf i hi).1,(hf i hi).2.1,fun k hk => ((hf i hi).2.2 k hk).1⟩,
    fun k i j hij hj hi' hj' => ((hf j hj).2.2 k hj').2 i hij hi'⟩
