import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R2
import Mathlib

/-!
# Alternating-group diameter when a generator is a three-cycle

Short paths in the graph of three-cycles give short conjugators. Pairing
transpositions then gives a word of polynomial length for each even permutation.
-/

-- Credit: @bigdegenenergy

open BabaiSeressConjectures Equiv Equiv.Perm

namespace ThreeCycleDiameter

private def Step {G : Type*} [Group G] (S : Set G) (a : G) : Prop :=
  a ∈ S ∨ a⁻¹ ∈ S

private lemma step_inv {G : Type*} [Group G] {S : Set G} {a : G}
    (h : Step S a) : Step S a⁻¹ := by
  simpa [Step, or_comm] using h

private def Short {G : Type*} [Group G] (S : Set G) (k : ℕ) (a : G) : Prop :=
  ∃ l : List G, (∀ b ∈ l, Step S b) ∧ l.prod = a ∧ l.length ≤ k

private lemma short_one {G : Type*} [Group G] (S : Set G) (k : ℕ) : Short S k 1 :=
  ⟨[], by simp, rfl, Nat.zero_le _⟩

private lemma short_step {G : Type*} [Group G] {S : Set G} {a : G}
    (h : Step S a) : Short S 1 a := ⟨[a], by simpa, by simp, by simp⟩

private lemma short_mono {G : Type*} [Group G] {S : Set G} {k j : ℕ} {a : G}
    (h : Short S k a) (hj : k ≤ j) : Short S j a := by
  obtain ⟨l, hl, rfl, hk⟩ := h
  exact ⟨l, hl, rfl, hk.trans hj⟩

private lemma short_mul {G : Type*} [Group G] {S : Set G} {k j : ℕ} {a b : G}
    (ha : Short S k a) (hb : Short S j b) : Short S (k + j) (a * b) := by
  obtain ⟨l, hl, rfl, hk⟩ := ha
  obtain ⟨m, hm, rfl, hj⟩ := hb
  refine ⟨l ++ m, ?_, List.prod_append, by simpa using Nat.add_le_add hk hj⟩
  intro b hb
  exact (List.mem_append.mp hb).elim (hl b) (hm b)

private lemma short_inv {G : Type*} [Group G] {S : Set G} {k : ℕ} {a : G}
    (ha : Short S k a) : Short S k a⁻¹ := by
  obtain ⟨l, hl, rfl, hk⟩ := ha
  refine ⟨l.reverse.map Inv.inv, ?_, ?_, by simpa using hk⟩
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    exact step_inv (hl _ (by simpa using hc))
  · induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev]
      rw [ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) (by simp only [List.length_cons] at hk; omega)]

private lemma short_edist {G : Type*} [Group G] {S : Set G} {k : ℕ} {a : G}
    (ha : Short S k a) (x : G) : (cayleyGraph S).edist x (x * a) ≤ (k : ℕ∞) := by
  obtain ⟨l, hl, rfl, hk⟩ := ha
  suffices h : ∀ (l : List G), (∀ b ∈ l, Step S b) → ∀ x : G,
      (cayleyGraph S).edist x (x * l.prod) ≤ (l.length : ℕ∞) from
    (h l hl x).trans (by exact_mod_cast hk)
  intro m
  induction m with
  | nil => simp
  | cons b m ih =>
    intro hm y
    have h₁ : (cayleyGraph S).edist y (y * b) ≤ 1 := by
      apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
      by_cases h : y = y * b
      · exact Or.inr h
      · left
        simpa [cayleyGraph, SimpleGraph.fromRel_adj, h, Step] using hm b (by simp)
    have h₂ := ih (fun c hc => hm c (List.mem_cons_of_mem _ hc)) (y * b)
    simpa [add_comm, mul_assoc] using
      (SimpleGraph.edist_triangle (G := cayleyGraph S) (u := y) (v := y * b)
        (w := (y * b) * m.prod)).trans (add_le_add h₁ h₂)

private abbrev Alt (α : Type*) [Fintype α] [DecidableEq α] := alternatingGroup α

private abbrev Cyc (α : Type*) [Fintype α] [DecidableEq α] :=
  {a : Alt α // (a : Perm α).IsThreeCycle}

private noncomputable instance cycFintype {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype (Cyc α) := Fintype.ofFinite _

-- A three-cycle is determined by three consecutive points on its cycle.
private lemma cycle_card {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype.card (Cyc α) ≤ (Fintype.card α) ^ 3 := by
  classical
  have h (a : Cyc α) : ∃ x, (a.val : Perm α) =
      swap x (a.val.val x) * swap (a.val.val x) (a.val.val (a.val.val x)) := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (a.property.card_support.symm ▸ (by decide : 0 < 3))
    exact ⟨x, a.property.eq_swap_mul_swap_iff_mem_support.mpr hx⟩
  choose x hx using h
  let f (a : Cyc α) : α × α × α := (x a, a.val.val (x a), a.val.val (a.val.val (x a)))
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    have he := congrArg (fun t : α × α × α => swap t.1 t.2.1 * swap t.2.1 t.2.2) hab
    exact (hx a).trans (he.trans (hx b).symm)
  simpa [pow_succ, mul_assoc] using Fintype.card_le_of_injective f hf

private def conjC {α : Type*} [Fintype α] [DecidableEq α]
    (g : Alt α) (x : Cyc α) : Cyc α :=
  ⟨g * x.val * g⁻¹, by
    change ((g : Perm α) * (x.val : Perm α) * (g : Perm α)⁻¹).IsThreeCycle
    simpa only [IsThreeCycle, cycleType_conj] using x.property⟩

private lemma conjC_mul {α : Type*} [Fintype α] [DecidableEq α]
    (a b : Alt α) (x : Cyc α) : conjC (a * b) x = conjC a (conjC b x) := by
  apply Subtype.ext
  change a * b * x.val * (a * b)⁻¹ = a * (b * x.val * b⁻¹) * a⁻¹
  group

private lemma conjC_one {α : Type*} [Fintype α] [DecidableEq α] (x : Cyc α) :
    conjC 1 x = x := by
  apply Subtype.ext
  change (1 : Alt α) * x.val * 1⁻¹ = x.val
  simp

private def conjGraph {α : Type*} [Fintype α] [DecidableEq α]
    (S : Set (Alt α)) : SimpleGraph (Cyc α) :=
  SimpleGraph.fromRel (fun x y => ∃ a, Step S a ∧ conjC a x = y)

private lemma conj_reachable {α : Type*} [Fintype α] [DecidableEq α]
    {S : Set (Alt α)} (x : Cyc α) (l : List (Alt α)) (hl : ∀ a ∈ l, Step S a) :
    (conjGraph S).Reachable x (conjC l.prod x) := by
  induction l with
  | nil => simp [conjC_one]
  | cons a l ih =>
    rw [List.prod_cons, conjC_mul]
    refine (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))).trans ?_
    by_cases h : conjC l.prod x = conjC a (conjC l.prod x)
    · rw [← h]
    · apply SimpleGraph.Adj.reachable
      rw [conjGraph, SimpleGraph.fromRel_adj]
      exact ⟨h, Or.inl ⟨a, hl a (by simp), rfl⟩⟩

private lemma conj_walk {α : Type*} [Fintype α] [DecidableEq α]
    {S : Set (Alt α)} {x y : Cyc α} (p : (conjGraph S).Walk x y) :
    ∃ a, Short S p.length a ∧ conjC a x = y := by
  induction p with
  | nil => exact ⟨1, short_one _ _, conjC_one _⟩
  | @cons x z y hz p ih =>
    obtain ⟨b, hb, hby⟩ := ih
    have ha : ∃ a, Step S a ∧ conjC a x = z := by
      rw [conjGraph, SimpleGraph.fromRel_adj] at hz
      rcases hz.2 with h | ⟨a, ha, hax⟩
      · exact h
      · refine ⟨a⁻¹, step_inv ha, ?_⟩
        rw [← hax, ← conjC_mul, inv_mul_cancel, conjC_one]
    obtain ⟨a, ha, hax⟩ := ha
    refine ⟨b * a, ?_, by rw [conjC_mul, hax, hby]⟩
    simpa [Nat.add_comm] using short_mul hb (short_step ha)

private lemma cycle_short {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 5 ≤ Nat.card α) {S : Set (Alt α)} (hS : Subgroup.closure S = ⊤)
    (x y : Cyc α) (hx : x.val ∈ S) : Short S (2 * (Fintype.card α)^3 + 1) y.val := by
  obtain ⟨g, hg⟩ := isConj_iff.mp (alternatingGroup.isThreeCycle_isConj hn x.property y.property)
  have hgm : g ∈ Submonoid.closure (S ∪ S⁻¹) := by
    rw [← Subgroup.closure_toSubmonoid, hS]
    trivial
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hgm
  have hxy : conjC l.prod x = y := Subtype.ext hg
  have hr : (conjGraph S).Reachable x y := by
    rw [← hxy]
    exact conj_reachable x l (fun a ha => hl a ha)
  obtain ⟨p, hp⟩ := hr.exists_isPath
  obtain ⟨a, ha, hay⟩ := conj_walk p
  have hlen := hp.length_lt.trans_le (cycle_card (α := α))
  have h := short_mul (short_mul ha (short_step (S := S) (Or.inl hx))) (short_inv ha)
  have he : a * x.val * a⁻¹ = y.val := congrArg Subtype.val hay
  rw [he] at h
  exact short_mono h (by omega)

-- Correcting one point at a time gives at most one transposition per point.
private lemma swap_list {α : Type*} [DecidableEq α] (xs : List α) (p : Perm α)
    (hx : ∀ x, p x ≠ x → x ∈ xs) :
    ∃ l : List (Perm α), l.prod = p ∧ (∀ a ∈ l, IsSwap a) ∧ l.length ≤ xs.length := by
  induction xs generalizing p with
  | nil =>
    have hp : p = 1 := Equiv.ext fun x => by
      by_contra h
      exact List.not_mem_nil (hx x h)
    subst p
    exact ⟨[], by simp⟩
  | cons x xs ih =>
    by_cases h : p x = x
    · obtain ⟨l, hprod, hl, hlen⟩ := ih p (fun y hy =>
        List.mem_of_ne_of_mem (by rintro rfl; exact hy h) (hx y hy))
      exact ⟨l, hprod, hl, by simp only [List.length_cons]; omega⟩
    · obtain ⟨l, hprod, hl, hlen⟩ := ih (swap x (p x) * p) (fun y hy => by
        obtain ⟨h₁, h₂⟩ := ne_and_ne_of_swap_mul_apply_ne_self hy
        exact List.mem_of_ne_of_mem h₂ (hx y h₁))
      refine ⟨swap x (p x) :: l, ?_, ?_, by simpa using hlen⟩
      · rw [List.prod_cons, hprod, swap_mul_self_mul]
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨x, p x, Ne.symm h, rfl⟩
        · exact hl a ha

private def PermShort {α : Type*} [Fintype α] [DecidableEq α]
    (S : Set (Alt α)) (k : ℕ) (p : Perm α) : Prop :=
  ∃ a : Alt α, (a : Perm α) = p ∧ Short S k a

private lemma permShort_mul {α : Type*} [Fintype α] [DecidableEq α]
    {S : Set (Alt α)} {k j : ℕ} {p q : Perm α} (hp : PermShort S k p)
    (hq : PermShort S j q) : PermShort S (k + j) (p * q) := by
  obtain ⟨a, rfl, ha⟩ := hp
  obtain ⟨b, rfl, hb⟩ := hq
  exact ⟨a * b, rfl, short_mul ha hb⟩

private lemma permShort_one {α : Type*} [Fintype α] [DecidableEq α]
    (S : Set (Alt α)) (k : ℕ) : PermShort S k 1 := ⟨1, rfl, short_one S k⟩

private lemma permShort_mono {α : Type*} [Fintype α] [DecidableEq α]
    {S : Set (Alt α)} {k j : ℕ} {p : Perm α} (hp : PermShort S k p) (h : k ≤ j) :
    PermShort S j p := by
  obtain ⟨a, rfl, ha⟩ := hp
  exact ⟨a, rfl, short_mono ha h⟩

private lemma swap_pair {α : Type*} [Fintype α] [DecidableEq α]
    {S : Set (Alt α)} {k : ℕ} (hc : ∀ p : Perm α, p.IsThreeCycle → PermShort S k p)
    {p q : Perm α} (hp : p.IsSwap) (hq : q.IsSwap) : PermShort S (k + k) (p * q) := by
  have same (a b c : α) (hab : a ≠ b) (hac : a ≠ c) :
      PermShort S k (swap a b * swap a c) := by
    by_cases hbc : b = c
    · subst c
      rw [swap_mul_self]
      exact permShort_one S k
    · exact hc _ (isThreeCycle_swap_mul_swap_same hab hac hbc)
  obtain ⟨a, b, hab, rfl⟩ := hp
  obtain ⟨c, d, hcd, rfl⟩ := hq
  by_cases hac : a = c
  · subst c
    exact permShort_mono (same a b d hab hcd) (Nat.le_add_right _ _)
  · have h : swap a b * swap c d = (swap a b * swap a c) * (swap c a * swap c d) := by
      simp [swap_comm c a, ← mul_assoc, mul_swap_mul_self]
    rw [h]
    exact permShort_mul (same a b c hab hac) (same c a d (Ne.symm hac) hcd)

private lemma even_list_short {α : Type*} [Fintype α] [DecidableEq α]
    {S : Set (Alt α)} {k : ℕ} (hc : ∀ p : Perm α, p.IsThreeCycle → PermShort S k p)
    (m : ℕ) (l : List (Perm α)) (hl : ∀ p ∈ l, IsSwap p) (hm : l.length = 2 * m) :
    PermShort S (l.length * k) l.prod := by
  induction m generalizing l with
  | zero =>
    have hnil : l = [] := List.length_eq_zero_iff.mp (by simpa using hm)
    subst l
    exact permShort_one S _
  | succ m ih =>
    rw [Nat.mul_succ] at hm
    obtain ⟨p, l, rfl⟩ := l.exists_of_length_succ hm
    rw [List.length_cons, Nat.succ_inj] at hm
    obtain ⟨q, l, rfl⟩ := l.exists_of_length_succ hm
    simp only [List.length_cons, Nat.succ_inj] at hm
    have h₁ := swap_pair hc (hl p (by simp)) (hl q (by simp))
    have h₂ := ih l (fun b hb => hl b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))) hm
    simpa only [List.length_cons, List.prod_cons, Nat.add_mul, one_mul, add_assoc,
      add_comm, add_left_comm, mul_assoc] using permShort_mul h₁ h₂

private lemma alt_short {α : Type*} [Fintype α] [DecidableEq α]
    {S : Set (Alt α)} {k : ℕ} (hc : ∀ p : Perm α, p.IsThreeCycle → PermShort S k p)
    (a : Alt α) : Short S (Fintype.card α * k) a := by
  classical
  obtain ⟨l, hp, hl, hlen⟩ := swap_list (Finset.univ.toList : List α) (a : Perm α)
    (by simp)
  have he : Even l.length :=
    (prod_list_swap_mem_alternatingGroup_iff_even_length hl).mp (hp ▸ a.property)
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  obtain ⟨b, hb, hbshort⟩ := even_list_short hc m l hl hm
  have hab : b = a := Subtype.ext (hb.trans hp)
  subst b
  exact short_mono hbshort (Nat.mul_le_mul_right k (by simpa using hlen))

lemma bound (n : ℕ) (hn : 5 ≤ n) (S : Set (Alt (Fin n)))
    (hS : Subgroup.closure S = ⊤) (hx : ∃ a ∈ S, (a : Perm (Fin n)).IsThreeCycle) :
    (cayleyGraph S).diam ≤ n ^ 5 := by
  obtain ⟨x, hx, hxcyc⟩ := hx
  have hshort (a : Alt (Fin n)) : Short S (n * (2 * n ^ 3 + 1)) a := by
    have h := alt_short (S := S) (k := 2 * n ^ 3 + 1) (fun p hp => by
      let b : Alt (Fin n) := ⟨p, hp.mem_alternatingGroup⟩
      refine ⟨b, rfl, ?_⟩
      have h := cycle_short (S := S) (by simpa using hn) hS ⟨x, hxcyc⟩ ⟨b, hp⟩ hx
      simpa using h) a
    simpa using h
  have hk : n * (2 * n ^ 3 + 1) ≤ n ^ 5 := by
    have hn3 : 0 < n ^ 3 := pow_pos (by omega) _
    have h₁ : 2 * n ^ 3 + 1 ≤ 3 * n ^ 3 := by omega
    have h₂ : 3 * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right _ (by omega)
    exact (Nat.mul_le_mul_left n (h₁.trans h₂)).trans_eq (by ring)
  apply ENat.toNat_le_of_le_natCast
  apply SimpleGraph.ediam_le_of_edist_le
  intro u v
  simpa using short_edist (short_mono (hshort (u⁻¹ * v)) hk) u

end ThreeCycleDiameter

theorem OMA.solution : OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R2.H1 :=
  ThreeCycleDiameter.bound

