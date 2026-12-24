import OMAReductions.R_arxiv_1909_09870_R1
import Mathlib

open scoped BigOperators
open Finset OMA.S_arxiv_1909_09870 OMA.R_arxiv_1909_09870_R1

namespace OMA.H1Proof

section Flow

variable {v e : ℕ} (s t : Fin e → Fin v)

def outFlow (f : Fin e → ℕ) (x : Fin v) : ℕ :=
  ∑ i : Fin e, if s i = x then f i else 0

def inFlow (f : Fin e → ℕ) (x : Fin v) : ℕ :=
  ∑ i : Fin e, if t i = x then f i else 0

def netFlow (f : Fin e → ℕ) (x : Fin v) : ℤ :=
  (outFlow s f x : ℤ) - (inFlow t f x : ℤ)

def imbalance (f : Fin e → ℕ) : ℕ :=
  ∑ x : Fin v, (netFlow s t f x).toNat

def resStep (f : Fin e → ℕ) (u w : Fin v) : Prop :=
  (∃ i : Fin e, s i = u ∧ t i = w ∧ 1 < f i) ∨
  (∃ i : Fin e, t i = u ∧ s i = w ∧ f i < 3)

lemma sum_outFlow (f : Fin e → ℕ) :
    ∑ x : Fin v, outFlow s f x = ∑ i : Fin e, f i := by
  unfold outFlow
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

lemma sum_inFlow (f : Fin e → ℕ) :
    ∑ x : Fin v, inFlow t f x = ∑ i : Fin e, f i := by
  unfold inFlow
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

lemma sum_netFlow (f : Fin e → ℕ) :
    ∑ x : Fin v, netFlow s t f x = 0 := by
  unfold netFlow
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ x : Fin v, (outFlow s f x : ℤ)) = ∑ i : Fin e, (f i : ℤ) := by
    exact_mod_cast sum_outFlow s f
  have h2 : (∑ x : Fin v, (inFlow t f x : ℤ)) = ∑ i : Fin e, (f i : ℤ) := by
    exact_mod_cast sum_inFlow t f
  rw [h1, h2, sub_self]

lemma cut_netFlow (f : Fin e → ℕ) (S : Finset (Fin v)) :
    ∑ x ∈ S, netFlow s t f x =
      (∑ i : Fin e, if s i ∈ S ∧ t i ∉ S then (f i : ℤ) else 0) -
      (∑ i : Fin e, if t i ∈ S ∧ s i ∉ S then (f i : ℤ) else 0) := by
  unfold netFlow outFlow inFlow
  rw [Finset.sum_sub_distrib]
  simp_rw [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  have h1 : (∑ x ∈ S, ∑ i : Fin e, if s i = x then (f i : ℤ) else 0) =
      ∑ i : Fin e, if s i ∈ S then (f i : ℤ) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp
  have h2 : (∑ x ∈ S, ∑ i : Fin e, if t i = x then (f i : ℤ) else 0) =
      ∑ i : Fin e, if t i ∈ S then (f i : ℤ) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp
  rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : s i ∈ S <;> by_cases ht : t i ∈ S <;> simp [hs, ht]

lemma exists_nodup_chain {α : Type*} {R : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen R x y) :
    ∃ L : List α, L.Nodup ∧ L.IsChain R ∧ L.head? = some x ∧ L.getLast? = some y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[y], List.nodup_singleton y, List.isChain_singleton y, rfl, rfl⟩
  | @head a b hab _ ih =>
    obtain ⟨L, hnd, hch, hhd, hlst⟩ := ih
    classical
    by_cases ha : a ∈ L
    · obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem ha
      refine ⟨a :: L₂, ?_, ?_, rfl, ?_⟩
      · exact (List.nodup_append.mp hnd).2.1
      · exact (List.isChain_append.mp hch).2.1
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a L₂)] at hlst
        exact hlst
    · refine ⟨a :: L, List.nodup_cons.mpr ⟨ha, hnd⟩, ?_, rfl, ?_⟩
      · cases L with
        | nil => simp at hhd
        | cons b' L' =>
          simp at hhd
          subst hhd
          exact List.isChain_cons_cons.mpr ⟨hab, hch⟩
      · cases L with
        | nil => simp at hhd
        | cons b' L' =>
          simpa using hlst

lemma augment_single (f : Fin e → ℕ) (hf : ∀ i, 1 ≤ f i ∧ f i ≤ 3)
    {u w : Fin v} (hstep : resStep s t f u w) :
    ∃ f' : Fin e → ℕ,
      (∀ i, 1 ≤ f' i ∧ f' i ≤ 3) ∧
      (∀ z, netFlow s t f' z = netFlow s t f z - (if z = u then 1 else 0) + (if z = w then 1 else 0)) ∧
      (∀ i, (s i ≠ u ∧ s i ≠ w) ∨ (t i ≠ u ∧ t i ≠ w) → f' i = f i) := by
  rcases hstep with ⟨i₀, hs₀, ht₀, hgt⟩ | ⟨i₀, ht₀, hs₀, hlt⟩
  · let f' : Fin e → ℕ := fun i => if i = i₀ then f i - 1 else f i
    refine ⟨f', ?_, ?_, ?_⟩
    · intro i
      dsimp [f']
      split_ifs with hi
      · subst hi; have := hf i; omega
      · exact hf i
    · intro z
      unfold netFlow outFlow inFlow
      simp_rw [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
      have hout : (∑ i : Fin e, if s i = z then (f' i : ℤ) else 0) =
          (∑ i : Fin e, if s i = z then (f i : ℤ) else 0) - (if z = u then 1 else 0) := by
        have hsub : (∑ i : Fin e, if s i = z then (f' i : ℤ) else 0) -
            (∑ i : Fin e, if s i = z then (f i : ℤ) else 0) = -(if z = u then 1 else 0) := by
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single i₀]
          · dsimp [f']
            rw [if_pos rfl, hs₀]
            have h1 : 1 ≤ f i₀ := (hf i₀).1
            by_cases hz : z = u
            · subst hz; simp; omega
            · have hz' : u ≠ z := fun h => hz h.symm
              simp [hz, hz']
          · intro i _ hi
            dsimp [f']
            rw [if_neg hi, sub_self]
          · intro h; exact (h (Finset.mem_univ i₀)).elim
        linarith
      have hin : (∑ i : Fin e, if t i = z then (f' i : ℤ) else 0) =
          (∑ i : Fin e, if t i = z then (f i : ℤ) else 0) - (if z = w then 1 else 0) := by
        have hsub : (∑ i : Fin e, if t i = z then (f' i : ℤ) else 0) -
            (∑ i : Fin e, if t i = z then (f i : ℤ) else 0) = -(if z = w then 1 else 0) := by
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single i₀]
          · dsimp [f']
            rw [if_pos rfl, ht₀]
            have h1 : 1 ≤ f i₀ := (hf i₀).1
            by_cases hz : z = w
            · subst hz; simp; omega
            · have hz' : w ≠ z := fun h => hz h.symm
              simp [hz, hz']
          · intro i _ hi
            dsimp [f']
            rw [if_neg hi, sub_self]
          · intro h; exact (h (Finset.mem_univ i₀)).elim
        linarith
      linarith
    · intro i hi
      dsimp [f']
      rw [if_neg]
      intro heq
      subst heq
      rcases hi with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1 hs₀
      · exact h2 ht₀
  · let f' : Fin e → ℕ := fun i => if i = i₀ then f i + 1 else f i
    refine ⟨f', ?_, ?_, ?_⟩
    · intro i
      dsimp [f']
      split_ifs with hi
      · subst hi; have := hf i; omega
      · exact hf i
    · intro z
      unfold netFlow outFlow inFlow
      simp_rw [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
      have hout : (∑ i : Fin e, if s i = z then (f' i : ℤ) else 0) =
          (∑ i : Fin e, if s i = z then (f i : ℤ) else 0) + (if z = w then 1 else 0) := by
        have hsub : (∑ i : Fin e, if s i = z then (f' i : ℤ) else 0) -
            (∑ i : Fin e, if s i = z then (f i : ℤ) else 0) = (if z = w then 1 else 0) := by
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single i₀]
          · dsimp [f']
            rw [if_pos rfl, hs₀]
            by_cases hz : z = w
            · subst hz; simp
            · have hz' : w ≠ z := fun h => hz h.symm
              simp [hz, hz']
          · intro i _ hi
            dsimp [f']
            rw [if_neg hi, sub_self]
          · intro h; exact (h (Finset.mem_univ i₀)).elim
        linarith
      have hin : (∑ i : Fin e, if t i = z then (f' i : ℤ) else 0) =
          (∑ i : Fin e, if t i = z then (f i : ℤ) else 0) + (if z = u then 1 else 0) := by
        have hsub : (∑ i : Fin e, if t i = z then (f' i : ℤ) else 0) -
            (∑ i : Fin e, if t i = z then (f i : ℤ) else 0) = (if z = u then 1 else 0) := by
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single i₀]
          · dsimp [f']
            rw [if_pos rfl, ht₀]
            by_cases hz : z = u
            · subst hz; simp
            · have hz' : u ≠ z := fun h => hz h.symm
              simp [hz, hz']
          · intro i _ hi
            dsimp [f']
            rw [if_neg hi, sub_self]
          · intro h; exact (h (Finset.mem_univ i₀)).elim
        linarith
      linarith
    · intro i hi
      dsimp [f']
      rw [if_neg]
      intro heq
      subst heq
      rcases hi with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 hs₀
      · exact h1 ht₀

lemma augment_chain (f : Fin e → ℕ) (hf : ∀ i, 1 ≤ f i ∧ f i ≤ 3) :
    ∀ (L : List (Fin v)) (x y : Fin v),
      L.Nodup → L.IsChain (resStep s t f) →
      L.head? = some x → L.getLast? = some y →
      ∃ f' : Fin e → ℕ,
        (∀ i, 1 ≤ f' i ∧ f' i ≤ 3) ∧
        (∀ z, netFlow s t f' z = netFlow s t f z - (if z = x then 1 else 0) + (if z = y then 1 else 0)) ∧
        (∀ i, s i ∉ L ∨ t i ∉ L → f' i = f i) := by
  intro L
  induction L with
  | nil =>
    intro x y _ _ hhd _
    simp at hhd
  | cons a L' ih =>
    intro x y hnd hch hhd hlst
    simp at hhd
    subst hhd
    cases L' with
    | nil =>
      simp at hlst
      subst hlst
      exact ⟨f, hf, fun z => by ring, fun _ _ => rfl⟩
    | cons b L'' =>
      have hnd' : (b :: L'').Nodup := (List.nodup_cons.mp hnd).2
      have ha_not : a ∉ b :: L'' := (List.nodup_cons.mp hnd).1
      have hch_ab : resStep s t f a b := (List.isChain_cons_cons.mp hch).1
      have hch' : (b :: L'').IsChain (resStep s t f) := (List.isChain_cons_cons.mp hch).2
      have hlst' : (b :: L'').getLast? = some y := by simpa using hlst
      obtain ⟨f₁, hf₁, hnet₁, hframe₁⟩ := ih b y hnd' hch' rfl hlst'
      have hstep₁ : resStep s t f₁ a b := by
        rcases hch_ab with ⟨i, hs, ht, hgt⟩ | ⟨i, ht, hs, hlt⟩
        · left
          refine ⟨i, hs, ht, ?_⟩
          have heq : f₁ i = f i := hframe₁ i (Or.inl (hs ▸ ha_not))
          omega
        · right
          refine ⟨i, ht, hs, ?_⟩
          have heq : f₁ i = f i := hframe₁ i (Or.inr (ht ▸ ha_not))
          omega
      obtain ⟨f₂, hf₂, hnet₂, hframe₂⟩ := augment_single s t f₁ hf₁ hstep₁
      refine ⟨f₂, hf₂, ?_, ?_⟩
      · intro z
        rw [hnet₂ z, hnet₁ z]
        ring
      · intro i hi
        have hnot_ab : (s i ≠ a ∧ s i ≠ b) ∨ (t i ≠ a ∧ t i ≠ b) := by
          rcases hi with hs | ht
          · left
            exact ⟨fun h => hs (h ▸ List.mem_cons_self),
              fun h => hs (List.mem_cons_of_mem a (h ▸ List.mem_cons_self))⟩
          · right
            exact ⟨fun h => ht (h ▸ List.mem_cons_self),
              fun h => ht (List.mem_cons_of_mem a (h ▸ List.mem_cons_self))⟩
        have hnot_L' : s i ∉ b :: L'' ∨ t i ∉ b :: L'' := by
          rcases hi with hs | ht
          · exact Or.inl (fun h => hs (List.mem_cons_of_mem a h))
          · exact Or.inr (fun h => ht (List.mem_cons_of_mem a h))
        rw [hframe₂ i hnot_ab, hframe₁ i hnot_L']

lemma exists_circulation
    (cut : ∀ S : Finset (Fin v), #{i | s i ∈ S ∧ t i ∉ S} ≤ 3 * #{i | t i ∈ S ∧ s i ∉ S}) :
    ∃ f : Fin e → ℕ, (∀ i, 1 ≤ f i ∧ f i ≤ 3) ∧
      ∀ x : Fin v, outFlow s f x = inFlow t f x := by
  have step_decrease :
      ∀ (f : Fin e → ℕ), (∀ i, 1 ≤ f i ∧ f i ≤ 3) → 0 < imbalance s t f →
        ∃ f' : Fin e → ℕ, (∀ i, 1 ≤ f' i ∧ f' i ≤ 3) ∧ imbalance s t f' < imbalance s t f := by
    intro f hf himb
    have hex_pos : ∃ x₀ : Fin v, 0 < netFlow s t f x₀ := by
      by_contra hno
      push Not at hno
      have hz : imbalance s t f = 0 := by
        unfold imbalance
        apply Finset.sum_eq_zero
        intro x _
        have := hno x
        omega
      omega
    obtain ⟨x₀, hx₀⟩ := hex_pos
    classical
    let S : Finset (Fin v) := Finset.univ.filter (fun z => Relation.ReflTransGen (resStep s t f) x₀ z)
    have hx₀S : x₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    by_cases hneg : ∃ y ∈ S, netFlow s t f y < 0
    · obtain ⟨y, hyS, hyneg⟩ := hneg
      have hreach : Relation.ReflTransGen (resStep s t f) x₀ y := (Finset.mem_filter.mp hyS).2
      obtain ⟨L, hnd, hch, hhd, hlst⟩ := exists_nodup_chain hreach
      obtain ⟨f', hf', hnet', _⟩ := augment_chain s t f hf L x₀ y hnd hch hhd hlst
      refine ⟨f', hf', ?_⟩
      unfold imbalance
      apply Finset.sum_lt_sum
      · intro z _
        have hz := hnet' z
        by_cases hzx : z = x₀
        · rw [hzx] at hz ⊢
          have hne : x₀ ≠ y := fun h => by subst h; omega
          simp [hne] at hz
          omega
        · by_cases hzy : z = y
          · rw [hzy] at hz ⊢
            have hne : y ≠ x₀ := fun h => hzx (hzy.trans h)
            simp [hne] at hz
            omega
          · simp [hzx, hzy] at hz
            omega
      · refine ⟨x₀, Finset.mem_univ _, ?_⟩
        have hz := hnet' x₀
        have hne : x₀ ≠ y := fun h => by subst h; omega
        simp [hne] at hz
        omega
    · push Not at hneg
      have hsum_pos : 0 < ∑ y ∈ S, netFlow s t f y := by
        have hle : netFlow s t f x₀ ≤ ∑ y ∈ S, netFlow s t f y :=
          Finset.single_le_sum (fun y hy => hneg y hy) hx₀S
        omega
      rw [cut_netFlow s t f S] at hsum_pos
      have hA : (∑ i : Fin e, if s i ∈ S ∧ t i ∉ S then (f i : ℤ) else 0) =
          (#{i | s i ∈ S ∧ t i ∉ S} : ℤ) := by
        have hcard : (#{i | s i ∈ S ∧ t i ∉ S} : ℤ) =
            ∑ i : Fin e, if s i ∈ S ∧ t i ∉ S then (1 : ℤ) else 0 := by
          simp [Finset.sum_boole]
        rw [hcard]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs with h
        · have hreach : Relation.ReflTransGen (resStep s t f) x₀ (s i) :=
            (Finset.mem_filter.mp h.1).2
          have hle1 : f i ≤ 1 := by
            by_contra hgt
            push Not at hgt
            have hstep : resStep s t f (s i) (t i) := Or.inl ⟨i, rfl, rfl, hgt⟩
            have htS : t i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach.tail hstep⟩
            exact h.2 htS
          have hge1 := (hf i).1
          have : f i = 1 := by omega
          simp [this]
        · rfl
      have hB : (∑ i : Fin e, if t i ∈ S ∧ s i ∉ S then (f i : ℤ) else 0) =
          3 * (#{i | t i ∈ S ∧ s i ∉ S} : ℤ) := by
        have hcard : 3 * (#{i | t i ∈ S ∧ s i ∉ S} : ℤ) =
            ∑ i : Fin e, if t i ∈ S ∧ s i ∉ S then (3 : ℤ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hcard]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs with h
        · have hreach : Relation.ReflTransGen (resStep s t f) x₀ (t i) :=
            (Finset.mem_filter.mp h.1).2
          have hge3 : 3 ≤ f i := by
            by_contra hlt
            push Not at hlt
            have hstep : resStep s t f (t i) (s i) := Or.inr ⟨i, rfl, rfl, hlt⟩
            have hsS : s i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach.tail hstep⟩
            exact h.2 hsS
          have hle3 := (hf i).2
          have : f i = 3 := by omega
          simp [this]
        · rfl
      rw [hA, hB] at hsum_pos
      have hcut : (#{i | s i ∈ S ∧ t i ∉ S} : ℤ) ≤ 3 * (#{i | t i ∈ S ∧ s i ∉ S} : ℤ) := by
        exact_mod_cast cut S
      omega
  have main_ind : ∀ n : ℕ, ∀ f : Fin e → ℕ,
      (∀ i, 1 ≤ f i ∧ f i ≤ 3) → imbalance s t f = n →
      ∃ f' : Fin e → ℕ, (∀ i, 1 ≤ f' i ∧ f' i ≤ 3) ∧ imbalance s t f' = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f hf hn
      by_cases h0 : n = 0
      · exact ⟨f, hf, hn.trans h0⟩
      · have hpos : 0 < imbalance s t f := by omega
        obtain ⟨f₁, hf₁, hlt⟩ := step_decrease f hf hpos
        exact ih (imbalance s t f₁) (by omega) f₁ hf₁ rfl
  obtain ⟨f, hf, h0⟩ := main_ind (imbalance s t (fun _ => 1)) (fun _ => 1)
    (fun _ => ⟨by omega, by omega⟩) rfl
  refine ⟨f, hf, ?_⟩
  have hle : ∀ x : Fin v, netFlow s t f x ≤ 0 := by
    intro x
    have hx : (netFlow s t f x).toNat = 0 := by
      have hmem : (netFlow s t f x).toNat ≤ imbalance s t f :=
        Finset.single_le_sum (f := fun z => (netFlow s t f z).toNat)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
      omega
    omega
  have heq0 : ∀ x : Fin v, netFlow s t f x = 0 := by
    intro x
    by_contra hne
    have hlt : netFlow s t f x < 0 := lt_of_le_of_ne (hle x) hne
    have hsum_neg : ∑ z : Fin v, netFlow s t f z < 0 := by
      have hle_sum : ∑ z : Fin v, netFlow s t f z ≤ netFlow s t f x := by
        have := Finset.sum_le_sum (s := Finset.univ.erase x) (f := fun z => netFlow s t f z)
          (g := fun _ => (0 : ℤ)) (fun z _ => hle z)
        simp only [Finset.sum_const_zero] at this
        have hadd := Finset.add_sum_erase Finset.univ (fun z => netFlow s t f z) (Finset.mem_univ x)
        linarith
      linarith
    have hsum_zero := sum_netFlow s t f
    linarith
  intro x
  have hx := heq0 x
  unfold netFlow at hx
  omega

end Flow

section Colouring

variable {v e : ℕ} (s t : Fin e → Fin v)

local instance instDecidableIncident (x : Fin v) (i : Fin e) : Decidable (incident s t x i) :=
  inferInstanceAs (Decidable (s i = x ∨ t i = x))

lemma inc_card_eq_three
    (loop : ∀ i, s i ≠ t i)
    (cub : ∀ x, #{i | s i = x} + #{i | t i = x} = 3)
    (x : Fin v) :
    #{i | incident s t x i} = 3 := by
  have hunion : Finset.univ.filter (fun i => incident s t x i) =
      Finset.univ.filter (fun i => s i = x) ∪ Finset.univ.filter (fun i => t i = x) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hdisj : Disjoint (Finset.univ.filter (fun i => s i = x))
      (Finset.univ.filter (fun i => t i = x)) := by
    rw [Finset.disjoint_filter]
    intro i _ hs ht
    exact loop i (hs.trans ht.symm)
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  exact cub x

lemma degree_split
    (loop : ∀ i, s i ≠ t i)
    (cub : ∀ x, #{i | s i = x} + #{i | t i = x} = 3)
    (f : Fin e → ℕ)
    (hf : ∀ i, 1 ≤ f i ∧ f i ≤ 3)
    (flow : ∀ x, outFlow s f x = inFlow t f x)
    (x : Fin v) :
    #{i | incident s t x i ∧ f i = 2} = 1 ∧
    #{i | incident s t x i ∧ f i ≠ 2} = 2 := by
  let I := Finset.univ.filter (fun i => incident s t x i)
  let I2 := Finset.univ.filter (fun i => incident s t x i ∧ f i = 2)
  let In2 := Finset.univ.filter (fun i => incident s t x i ∧ f i ≠ 2)
  have hI : I.card = 3 := inc_card_eq_three s t loop cub x
  have hpart : I2.card + In2.card = I.card := by
    have hun : I2 ∪ In2 = I := by
      ext i
      simp only [I2, In2, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h2 : f i = 2 <;> simp [h2]
    have hdj : Disjoint I2 In2 := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; exact h2.2 h1.2
    rw [← Finset.card_union_of_disjoint hdj, hun]
  have hsum_even : 2 ∣ ∑ i ∈ I, f i := by
    have hunion : I = Finset.univ.filter (fun i => s i = x) ∪
        Finset.univ.filter (fun i => t i = x) := by
      ext i
      simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    have hdisj : Disjoint (Finset.univ.filter (fun i => s i = x))
        (Finset.univ.filter (fun i => t i = x)) := by
      rw [Finset.disjoint_filter]
      intro i _ hs ht; exact loop i (hs.trans ht.symm)
    rw [hunion, Finset.sum_union hdisj]
    have hs : ∑ i ∈ Finset.univ.filter (fun i => s i = x), f i = outFlow s f x := by
      unfold outFlow; rw [Finset.sum_filter]
    have ht : ∑ i ∈ Finset.univ.filter (fun i => t i = x), f i = inFlow t f x := by
      unfold inFlow; rw [Finset.sum_filter]
    rw [hs, ht, flow x]
    exact ⟨inFlow t f x, by ring⟩
  have hsum_plus_even : 2 ∣ ∑ i ∈ I, (f i + if f i ≠ 2 then 1 else 0) := by
    apply Finset.dvd_sum
    intro i _
    have := hf i
    split_ifs <;> omega
  have hIn2_eq : ∑ i ∈ I, (if f i ≠ 2 then 1 else 0) = In2.card := by
    simp only [In2, I, Finset.sum_boole, Finset.filter_filter, Nat.cast_id]
  rw [Finset.sum_add_distrib, hIn2_eq] at hsum_plus_even
  have hIn2_even : 2 ∣ In2.card := (Nat.dvd_add_right hsum_even).mp hsum_plus_even
  have hIn2_ne0 : In2.card ≠ 0 := by
    intro h0
    have hall2 : ∀ i, incident s t x i → f i = 2 := by
      intro i hi
      by_contra hne
      have hmem : i ∈ In2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hne⟩
      have := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    have hout : outFlow s f x = 2 * #{i | s i = x} := by
      unfold outFlow
      rw [← Finset.sum_filter]
      have : ∑ i ∈ Finset.univ.filter (fun i => s i = x), f i =
          ∑ i ∈ Finset.univ.filter (fun i => s i = x), 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hall2 i (Or.inl (Finset.mem_filter.mp hi).2)
      rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hin : inFlow t f x = 2 * #{i | t i = x} := by
      unfold inFlow
      rw [← Finset.sum_filter]
      have : ∑ i ∈ Finset.univ.filter (fun i => t i = x), f i =
          ∑ i ∈ Finset.univ.filter (fun i => t i = x), 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hall2 i (Or.inr (Finset.mem_filter.mp hi).2)
      rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hfl := flow x
    have hcub := cub x
    omega
  change I2.card = 1 ∧ In2.card = 2
  omega

def adjE (f : Fin e → ℕ) (x y : Fin v) : Prop :=
  ∃ i : Fin e, f i ≠ 2 ∧ ((s i = x ∧ t i = y) ∨ (s i = y ∧ t i = x))

lemma adjE_symm (f : Fin e → ℕ) {x y : Fin v} (h : adjE s t f x y) : adjE s t f y x := by
  rcases h with ⟨i, hne, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
  · exact ⟨i, hne, Or.inr ⟨hs, ht⟩⟩
  · exact ⟨i, hne, Or.inl ⟨hs, ht⟩⟩

lemma reachE_symm (f : Fin e → ℕ) {x y : Fin v}
    (h : Relation.ReflTransGen (adjE s t f) x y) :
    Relation.ReflTransGen (adjE s t f) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (adjE_symm s t f hstep) ih

lemma comp_card_even
    (loop : ∀ i, s i ≠ t i)
    (cub : ∀ x, #{i | s i = x} + #{i | t i = x} = 3)
    (f : Fin e → ℕ)
    (hf : ∀ i, 1 ≤ f i ∧ f i ≤ 3)
    (flow : ∀ x, outFlow s f x = inFlow t f x)
    (C : Finset (Fin v))
    (hclosed : ∀ i, f i ≠ 2 → (s i ∈ C ↔ t i ∈ C)) :
    2 ∣ C.card := by
  have hbal : (∑ i : Fin e, if s i ∈ C ∧ t i ∉ C then (f i : ℤ) else 0) =
      ∑ i : Fin e, if t i ∈ C ∧ s i ∉ C then (f i : ℤ) else 0 := by
    have h0 : ∑ x ∈ C, netFlow s t f x = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      unfold netFlow
      rw [flow x, sub_self]
    rw [cut_netFlow s t f C] at h0
    linarith
  have hL : (∑ i : Fin e, if s i ∈ C ∧ t i ∉ C then (f i : ℤ) else 0) =
      2 * (#{i | f i = 2 ∧ s i ∈ C ∧ t i ∉ C} : ℤ) := by
    have hcard : 2 * (#{i | f i = 2 ∧ s i ∈ C ∧ t i ∉ C} : ℤ) =
        ∑ i : Fin e, if f i = 2 ∧ s i ∈ C ∧ t i ∉ C then (2 : ℤ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hcard]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hcross : s i ∈ C ∧ t i ∉ C
    · have hf2 : f i = 2 := by
        by_contra hne
        exact hcross.2 ((hclosed i hne).mp hcross.1)
      simp [hcross, hf2]
    · simp [hcross]
  have hR : (∑ i : Fin e, if t i ∈ C ∧ s i ∉ C then (f i : ℤ) else 0) =
      2 * (#{i | f i = 2 ∧ t i ∈ C ∧ s i ∉ C} : ℤ) := by
    have hcard : 2 * (#{i | f i = 2 ∧ t i ∈ C ∧ s i ∉ C} : ℤ) =
        ∑ i : Fin e, if f i = 2 ∧ t i ∈ C ∧ s i ∉ C then (2 : ℤ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hcard]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hcross : t i ∈ C ∧ s i ∉ C
    · have hf2 : f i = 2 := by
        by_contra hne
        exact hcross.2 ((hclosed i hne).mpr hcross.1)
      simp [hcross, hf2]
    · simp [hcross]
  rw [hL, hR] at hbal
  have heq_cross : #{i | f i = 2 ∧ s i ∈ C ∧ t i ∉ C} = #{i | f i = 2 ∧ t i ∈ C ∧ s i ∉ C} := by
    omega
  have hsumC : C.card = ∑ x ∈ C, #{i | incident s t x i ∧ f i = 2} := by
    have h1 : ∑ x ∈ C, #{i | incident s t x i ∧ f i = 2} = ∑ _x ∈ C, 1 := by
      apply Finset.sum_congr rfl
      intro x _
      exact (degree_split s t loop cub f hf flow x).1
    rw [h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hdouble : ∑ x ∈ C, #{i | incident s t x i ∧ f i = 2} =
      #{i | f i = 2 ∧ s i ∈ C ∧ t i ∉ C} + #{i | f i = 2 ∧ t i ∈ C ∧ s i ∉ C} +
      2 * #{i | f i = 2 ∧ s i ∈ C ∧ t i ∈ C} := by
    simp only [← show ∀ (p : Fin e → Prop) [DecidablePred p],
      (∑ i : Fin e, if p i then 1 else 0 : ℕ) = #{i | p i} from fun p _ => by simp [Finset.sum_boole]]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hsplit : (∑ x ∈ C, if incident s t x i ∧ f i = 2 then 1 else 0) =
        if f i = 2 then (if s i ∈ C then 1 else 0) + (if t i ∈ C then 1 else 0) else 0 := by
      by_cases hf2 : f i = 2
      · simp only [hf2, and_true, ↓reduceIte]
        have hstep : ∀ x : Fin v, (if incident s t x i then (1 : ℕ) else 0) =
            (if s i = x then 1 else 0) + (if t i = x then 1 else 0) := by
          intro x
          unfold incident
          by_cases hs : s i = x <;> by_cases ht : t i = x
          · exact absurd (hs.trans ht.symm) (loop i)
          · simp [hs, ht]
          · simp [hs, ht]
          · simp [hs, ht]
        simp_rw [hstep, Finset.sum_add_distrib]
        simp
      · simp [hf2]
    rw [hsplit]
    by_cases hf2 : f i = 2 <;> by_cases hs : s i ∈ C <;> by_cases ht : t i ∈ C <;>
      simp [hf2, hs, ht]
  omega

lemma two_inv_no_orbit_turn {α : Type*} (turn flip : α → α)
    (hturn_inv : ∀ u, turn (turn u) = u)
    (hflip_inv : ∀ u, flip (flip u) = u)
    (hturn_ne : ∀ u, turn u ≠ u)
    (hflip_ne : ∀ u, flip u ≠ u) :
    ∀ (m : ℕ) (u : α), (turn ∘ flip)^[m] u ≠ turn u := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro u h
    match m with
    | 0 =>
      simp only [Function.iterate_zero, id_eq] at h
      exact hturn_ne u h.symm
    | 1 =>
      simp only [Function.iterate_one, Function.comp_apply] at h
      have h1 : flip u = u := by
        have := congrArg turn h
        rwa [hturn_inv, hturn_inv] at this
      exact hflip_ne u h1
    | m' + 2 =>
      have hstep : turn (flip ((turn ∘ flip)^[m' + 1] u)) = turn u := by
        simpa [Function.iterate_succ_apply'] using h
      have h1 : flip ((turn ∘ flip)^[m' + 1] u) = u := by
        have := congrArg turn hstep
        rwa [hturn_inv, hturn_inv] at this
      have h2 : (turn ∘ flip)^[m' + 1] u = flip u := by
        have := congrArg flip h1
        rwa [hflip_inv] at this
      have h3 : (turn ∘ flip)^[m'] ((turn ∘ flip) u) = turn ((turn ∘ flip) u) := by
        rw [← Function.iterate_succ_apply (turn ∘ flip) m' u, h2]
        simp [Function.comp_apply, hturn_inv]
      exact ih m' (by omega) ((turn ∘ flip) u) h3

lemma exists_period_of_bijective {α : Type*} [Finite α] (g : α → α)
    (hg : Function.Bijective g) (d : α) :
    ∃ p : ℕ, 0 < p ∧ g^[p] d = d := by
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => g^[n] d)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨b - a, by omega, ?_⟩
    have hiter : g^[a] (g^[b - a] d) = g^[a] d := by
      rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, ← heq]
    exact hg.1.iterate a hiter
  · refine ⟨a - b, by omega, ?_⟩
    have hiter : g^[b] (g^[a - b] d) = g^[b] d := by
      rw [← Function.iterate_add_apply, show b + (a - b) = a by omega, heq]
    exact hg.1.iterate b hiter

lemma iterate_mod_period {α : Type*} (g : α → α) (d : α) (p : ℕ)
    (hp : g^[p] d = d) (n : ℕ) :
    g^[n] d = g^[n % p] d := by
  have hmul : ∀ q : ℕ, g^[p * q] d = d := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hp]
  have hdiv := (Nat.div_add_mod n p).symm
  conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply, hmul]

lemma colour_from_flow
    (loop : ∀ i, s i ≠ t i)
    (cub : ∀ x, #{i | s i = x} + #{i | t i = x} = 3)
    (f : Fin e → ℕ)
    (hf : ∀ i, 1 ≤ f i ∧ f i ≤ 3)
    (flow : ∀ x, outFlow s f x = inFlow t f x) :
    threeEdgeColourable s t := by
  classical
  let D := {p : Fin v × Fin e // f p.2 ≠ 2 ∧ incident s t p.1 p.2}
  let otherV : Fin v → Fin e → Fin v := fun x i => if s i = x then t i else s i
  have hotherV_ne : ∀ x i, incident s t x i → otherV x i ≠ x := by
    intro x i hi
    dsimp [otherV]
    split_ifs with hs
    · intro ht; exact loop i (hs.trans ht.symm)
    · rcases hi with h | _
      · exact (hs h).elim
      · exact hs
  have hotherV_inc : ∀ x i, incident s t x i → incident s t (otherV x i) i := by
    intro x i hi
    dsimp [otherV]
    split_ifs with hs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hotherV_inv : ∀ x i, incident s t x i → otherV (otherV x i) i = x := by
    intro x i hi
    dsimp [otherV]
    by_cases hs : s i = x
    · rw [if_pos hs, if_neg (loop i), hs]
    · rw [if_neg hs, if_pos rfl]
      rcases hi with h | h
      · exact (hs h).elim
      · exact h
  let flip : D → D := fun d => ⟨(otherV d.1.1 d.1.2, d.1.2), d.2.1, hotherV_inc _ _ d.2.2⟩
  have hflip_inv : ∀ d : D, flip (flip d) = d := by
    intro d
    apply Subtype.ext
    apply Prod.ext
    · exact hotherV_inv d.1.1 d.1.2 d.2.2
    · rfl
  have hflip_ne : ∀ d : D, flip d ≠ d := by
    intro d h
    have hv := congrArg (fun u : D => u.1.1) h
    exact hotherV_ne d.1.1 d.1.2 d.2.2 hv
  have hE2 : ∀ x : Fin v, #{i | incident s t x i ∧ f i ≠ 2} = 2 :=
    fun x => (degree_split s t loop cub f hf flow x).2
  have hex_otherE : ∀ (x : Fin v) (i : Fin e), incident s t x i → f i ≠ 2 →
      ∃ j : Fin e, j ≠ i ∧ incident s t x j ∧ f j ≠ 2 := by
    intro x i hi hfi
    let E_x := Finset.univ.filter (fun j => incident s t x j ∧ f j ≠ 2)
    have hcard : E_x.card = 2 := hE2 x
    have hi_mem : i ∈ E_x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hfi⟩
    have hcard_erase : (E_x.erase i).card = 1 := by
      rw [Finset.card_erase_of_mem hi_mem, hcard]
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (E_x.erase i).card)
    have hj' := Finset.mem_erase.mp hj
    have hjE := (Finset.mem_filter.mp hj'.2).2
    exact ⟨j, hj'.1, hjE.1, hjE.2⟩
  have huniq_otherE : ∀ (x : Fin v) (i j₁ j₂ : Fin e),
      incident s t x i → f i ≠ 2 →
      j₁ ≠ i → incident s t x j₁ → f j₁ ≠ 2 →
      j₂ ≠ i → incident s t x j₂ → f j₂ ≠ 2 → j₁ = j₂ := by
    intro x i j₁ j₂ hi hfi h1ne h1i h1f h2ne h2i h2f
    by_contra h12
    let E_x := Finset.univ.filter (fun j => incident s t x j ∧ f j ≠ 2)
    have hsub : ({i, j₁, j₂} : Finset (Fin e)) ⊆ E_x := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption, by assumption⟩
    have hcard3 : ({i, j₁, j₂} : Finset (Fin e)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h12]
      · simp [h1ne.symm, h2ne.symm]
    have hle := Finset.card_le_card hsub
    have h2 : E_x.card = 2 := hE2 x
    omega
  let otherE (d : D) : Fin e := Classical.choose (hex_otherE d.1.1 d.1.2 d.2.2 d.2.1)
  have hotherE_spec : ∀ d : D, otherE d ≠ d.1.2 ∧ incident s t d.1.1 (otherE d) ∧ f (otherE d) ≠ 2 :=
    fun d => Classical.choose_spec (hex_otherE d.1.1 d.1.2 d.2.2 d.2.1)
  let turn : D → D := fun d => ⟨(d.1.1, otherE d), (hotherE_spec d).2.2, (hotherE_spec d).2.1⟩
  have hturn_ne : ∀ d : D, turn d ≠ d := by
    intro d h
    have he := congrArg (fun u : D => u.1.2) h
    exact (hotherE_spec d).1 he
  have hturn_inv : ∀ d : D, turn (turn d) = d := by
    intro d
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have h1 := hotherE_spec (turn d)
      have h2 := hotherE_spec d
      exact huniq_otherE d.1.1 (otherE d) (otherE (turn d)) d.1.2
        h2.2.1 h2.2.2 h1.1 h1.2.1 h1.2.2 h2.1.symm d.2.2 d.2.1
  let g : D → D := turn ∘ flip
  have hg_bij : Function.Bijective g := by
    have hturn_bij : Function.Bijective turn :=
      Function.Involutive.bijective hturn_inv
    have hflip_bij : Function.Bijective flip :=
      Function.Involutive.bijective hflip_inv
    exact hturn_bij.comp hflip_bij
  have hno_turn : ∀ (m : ℕ) (u : D), g^[m] u ≠ turn u :=
    two_inv_no_orbit_turn turn flip hturn_inv hflip_inv hturn_ne hflip_ne
  have hno_flip : ∀ (m : ℕ) (u : D), g^[m] u ≠ flip u := by
    intro m u h
    cases m with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at h
      exact hflip_ne u h.symm
    | succ m' =>
      have h' : g^[m'] (g u) = turn (g u) := by
        rw [← Function.iterate_succ_apply g m' u, h]
        simp [g, Function.comp_apply, hturn_inv]
      exact hno_turn m' (g u) h'
  let period (d : D) : ℕ := Nat.find (exists_period_of_bijective g hg_bij d)
  have hper_pos : ∀ d : D, 0 < period d :=
    fun d => (Nat.find_spec (exists_period_of_bijective g hg_bij d)).1
  have hper_eq : ∀ d : D, g^[period d] d = d :=
    fun d => (Nat.find_spec (exists_period_of_bijective g hg_bij d)).2
  have hper_min : ∀ (d : D) (m : ℕ), 0 < m → m < period d → g^[m] d ≠ d := by
    intro d m hm hlt heq
    exact Nat.find_min (exists_period_of_bijective g hg_bij d) hlt ⟨hm, heq⟩
  have hmod : ∀ (d : D) (n : ℕ), g^[n] d = g^[n % period d] d :=
    fun d n => iterate_mod_period g d (period d) (hper_eq d) n
  have hprev : ∀ (d : D) (k : Fin (period d)),
      let k' := (k.1 + period d - 1) % period d
      k' < period d ∧ g (g^[k'] d) = g^[k.1] d ∧
      flip (g^[k'] d) = turn (g^[k.1] d) ∧
      (g^[k'] d).1.2 = otherE (g^[k.1] d) := by
    intro d k
    let k' := (k.1 + period d - 1) % period d
    have hk'lt : k' < period d := Nat.mod_lt _ (hper_pos d)
    have hg_k' : g (g^[k'] d) = g^[k.1] d := by
      rw [← Function.iterate_succ_apply' g k' d, hmod d (k' + 1)]
      have hmod1 : (k' + 1) % period d = k.1 := by
        have hklt := k.2
        have hp := hper_pos d
        by_cases hk0 : k.1 = 0
        · have hk'eq : k' = period d - 1 := by
            dsimp [k']
            rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hk'eq, hk0, show period d - 1 + 1 = period d by omega, Nat.mod_self]
        · have hk'eq : k' = k.1 - 1 := by
            dsimp [k']
            rw [show k.1 + period d - 1 = (k.1 - 1) + period d by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hk'eq, show k.1 - 1 + 1 = k.1 by omega, Nat.mod_eq_of_lt hklt]
      rw [hmod1]
    have hflip_k' : flip (g^[k'] d) = turn (g^[k.1] d) := by
      have := congrArg turn hg_k'
      simpa [g, Function.comp_apply, hturn_inv] using this
    have he_k' : (g^[k'] d).1.2 = otherE (g^[k.1] d) := by
      have h1 := congrArg (fun w : D => w.1.2) hflip_k'
      simpa [flip, turn] using h1
    exact ⟨hk'lt, hg_k', hflip_k', he_k'⟩
  have hv_inj : ∀ (d : D) (a b : ℕ), a < period d → b < period d →
      (g^[a] d).1.1 = (g^[b] d).1.1 → a = b := by
    intro d a b ha hb hv
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha hv.symm (Ne.symm hne) (by omega)
    let ua := g^[a] d
    let ub := g^[b] d
    have heq_sub : g^[b - a] ua = ub := by
      dsimp [ua, ub]
      rw [← Function.iterate_add_apply, show b - a + a = b by omega]
    by_cases he : ub.1.2 = ua.1.2
    · have hu : ub = ua := Subtype.ext (Prod.ext hv.symm he)
      rw [hu] at heq_sub
      have hper_d : g^[b - a] d = d := by
        have h1 : g^[a] (g^[b - a] d) = g^[a] d := by
          rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
          exact heq_sub
        exact hg_bij.1.iterate a h1
      exact hper_min d (b - a) (by omega) (by omega) hper_d
    · have hturn_eq : ub = turn ua := by
        apply Subtype.ext
        apply Prod.ext
        · exact hv.symm
        · have hsp := hotherE_spec ua
          exact huniq_otherE ua.1.1 ua.1.2 ub.1.2 (otherE ua)
            ua.2.2 ua.2.1 he (hv ▸ ub.2.2) ub.2.1 hsp.1 hsp.2.1 hsp.2.2
      rw [hturn_eq] at heq_sub
      exact hno_turn (b - a) ua heq_sub
  have he_inj : ∀ (d : D) (a b : ℕ), a < period d → b < period d →
      (g^[a] d).1.2 = (g^[b] d).1.2 → a = b := by
    intro d a b ha hb he
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha he.symm (Ne.symm hne) (by omega)
    let ua := g^[a] d
    let ub := g^[b] d
    have hne_v : ub.1.1 ≠ ua.1.1 := fun hv => hne (hv_inj d a b ha hb hv.symm)
    have hub_flip : ub = flip ua := by
      have he' : ua.1.2 = ub.1.2 := he
      apply Subtype.ext
      apply Prod.ext
      · dsimp [flip, otherV]
        rcases ua.2.2 with hsa | hta <;> rcases ub.2.2 with hsb | htb
        · have : ub.1.1 = ua.1.1 := by rw [← hsb, ← he', hsa]
          exact absurd this hne_v
        · rw [if_pos hsa, he', htb]
        · have hns : s ua.1.2 ≠ ua.1.1 := fun h => loop ua.1.2 (h.trans hta.symm)
          rw [if_neg hns, he', hsb]
        · have : ub.1.1 = ua.1.1 := by rw [← htb, ← he', hta]
          exact absurd this hne_v
      · exact he'.symm
    have hiter : g^[b - a] ua = flip ua := by
      dsimp [ua]
      rw [← Function.iterate_add_apply, show b - a + a = b by omega]
      exact hub_flip
    exact hno_flip (b - a) ua hiter
  have hadj_g : ∀ u : D, adjE s t f u.1.1 (g u).1.1 := by
    intro u
    refine ⟨u.1.2, u.2.1, ?_⟩
    dsimp [g, turn, flip, otherV]
    rcases u.2.2 with hs | ht
    · left; exact ⟨hs, by rw [if_pos hs]⟩
    · right
      have hns : s u.1.2 ≠ u.1.1 := fun h => loop u.1.2 (h.trans ht.symm)
      exact ⟨by rw [if_neg hns], ht⟩
  let comp (x : Fin v) : Finset (Fin v) :=
    Finset.univ.filter (fun y => Relation.ReflTransGen (adjE s t f) x y)
  have hcomp_closed : ∀ (x : Fin v) (i : Fin e), f i ≠ 2 → (s i ∈ comp x ↔ t i ∈ comp x) := by
    intro x i hfi
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hs
      exact hs.tail ⟨i, hfi, Or.inl ⟨rfl, rfl⟩⟩
    · intro ht
      exact ht.tail ⟨i, hfi, Or.inr ⟨rfl, rfl⟩⟩
  have hcomp_eq : ∀ {x y : Fin v}, Relation.ReflTransGen (adjE s t f) x y → comp x = comp y := by
    intro x y hxy
    ext z
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hxz => (reachE_symm s t f hxy).trans hxz, fun hyz => hxy.trans hyz⟩
  have horbit_eq_comp : ∀ d : D,
      Finset.image (fun k : Fin (period d) => (g^[k.1] d).1.1) Finset.univ = comp d.1.1 := by
    intro d
    let Vd := Finset.image (fun k : Fin (period d) => (g^[k.1] d).1.1) Finset.univ
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      induction k.1 with
      | zero => exact Relation.ReflTransGen.refl
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact ih.tail (hadj_g (g^[m] d))
    · intro y hy
      have hreach : Relation.ReflTransGen (adjE s t f) d.1.1 y := (Finset.mem_filter.mp hy).2
      clear hy
      have h0 : d.1.1 ∈ Vd :=
        Finset.mem_image.mpr ⟨⟨0, hper_pos d⟩, Finset.mem_univ _, rfl⟩
      induction hreach with
      | refl => exact h0
      | @tail x z _ hxz ih =>
        obtain ⟨k, _, hkx⟩ := Finset.mem_image.mp ih
        rcases hxz with ⟨j, hfj, ⟨hsj, htz⟩ | ⟨hsz, htj⟩⟩
        · have hj_inc : incident s t x j := Or.inl hsj
          let u := g^[k.1] d
          have hux : u.1.1 = x := hkx
          by_cases hju : j = u.1.2
          · refine Finset.mem_image.mpr ⟨⟨(k.1 + 1) % period d, Nat.mod_lt _ (hper_pos d)⟩,
              Finset.mem_univ _, ?_⟩
            rw [← hmod d (k.1 + 1), Function.iterate_succ_apply']
            change (g u).1.1 = z
            dsimp [g, turn, flip, otherV]
            rw [← hju, if_pos (hsj.trans hux.symm), htz]
          · have hjt : j = otherE u := by
              have hsp := hotherE_spec u
              exact huniq_otherE u.1.1 u.1.2 j (otherE u) u.2.2 u.2.1
                hju (hux ▸ hj_inc) hfj hsp.1 hsp.2.1 hsp.2.2
            let k' : ℕ := (k.1 + period d - 1) % period d
            obtain ⟨hk'lt, _, hflip_k', _⟩ := hprev d k
            have hv_k' : (g^[k'] d).1.1 = z := by
              have h1 := congrArg (fun w : D => w.1.1) (congrArg flip hflip_k')
              rw [hflip_inv] at h1
              rw [h1]
              change otherV u.1.1 (otherE u) = z
              rw [← hjt]
              dsimp [otherV]
              rw [if_pos (hsj.trans hux.symm), htz]
            exact Finset.mem_image.mpr ⟨⟨k', hk'lt⟩, Finset.mem_univ _, hv_k'⟩
        · have hj_inc : incident s t x j := Or.inr htj
          let u := g^[k.1] d
          have hux : u.1.1 = x := hkx
          by_cases hju : j = u.1.2
          · refine Finset.mem_image.mpr ⟨⟨(k.1 + 1) % period d, Nat.mod_lt _ (hper_pos d)⟩,
              Finset.mem_univ _, ?_⟩
            rw [← hmod d (k.1 + 1), Function.iterate_succ_apply']
            change (g u).1.1 = z
            dsimp [g, turn, flip, otherV]
            have hns : s j ≠ u.1.1 := fun h => loop j (h.trans (htj.trans hux.symm).symm)
            rw [← hju, if_neg hns, hsz]
          · have hjt : j = otherE u := by
              have hsp := hotherE_spec u
              exact huniq_otherE u.1.1 u.1.2 j (otherE u) u.2.2 u.2.1
                hju (hux ▸ hj_inc) hfj hsp.1 hsp.2.1 hsp.2.2
            let k' : ℕ := (k.1 + period d - 1) % period d
            obtain ⟨hk'lt, _, hflip_k', _⟩ := hprev d k
            have hv_k' : (g^[k'] d).1.1 = z := by
              have h1 := congrArg (fun w : D => w.1.1) (congrArg flip hflip_k')
              rw [hflip_inv] at h1
              rw [h1]
              change otherV u.1.1 (otherE u) = z
              rw [← hjt]
              dsimp [otherV]
              have hns : s j ≠ u.1.1 := fun h => loop j (h.trans (htj.trans hux.symm).symm)
              rw [if_neg hns, hsz]
            exact Finset.mem_image.mpr ⟨⟨k', hk'lt⟩, Finset.mem_univ _, hv_k'⟩
  have hper_even : ∀ d : D, 2 ∣ period d := by
    intro d
    have hcard : (comp d.1.1).card = period d := by
      rw [← horbit_eq_comp d, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Fin.ext (hv_inj d a.1 b.1 a.2 b.2 hab)
    rw [← hcard]
    exact comp_card_even s t loop cub f hf flow (comp d.1.1) (hcomp_closed d.1.1)
  have hcomp_ne : ∀ x : Fin v, (comp x).Nonempty :=
    fun x => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
  let repV (x : Fin v) : Fin v := (comp x).min' (hcomp_ne x)
  have hrepV_mem : ∀ x : Fin v, repV x ∈ comp x := fun x => Finset.min'_mem _ _
  have hrepV_eq : ∀ {x y : Fin v}, comp x = comp y → repV x = repV y := by
    intro x y h
    simp only [repV, h]
  have hE2_ne : ∀ x : Fin v, (Finset.univ.filter (fun j => incident s t x j ∧ f j ≠ 2)).Nonempty :=
    fun x => Finset.card_pos.mp (by rw [hE2 x]; omega)
  let repEOfV (r : Fin v) : Fin e :=
    (Finset.univ.filter (fun j => incident s t r j ∧ f j ≠ 2)).min' (hE2_ne r)
  have hrepEOfV_spec : ∀ r : Fin v, incident s t r (repEOfV r) ∧ f (repEOfV r) ≠ 2 := fun r =>
    (Finset.mem_filter.mp
      (Finset.min'_mem (Finset.univ.filter (fun j => incident s t r j ∧ f j ≠ 2))
        (hE2_ne r))).2
  let baseDOfV (r : Fin v) : D := ⟨(r, repEOfV r), (hrepEOfV_spec r).2, (hrepEOfV_spec r).1⟩
  let baseD (x : Fin v) : D := baseDOfV (repV x)
  have hbaseD_eq : ∀ {x y : Fin v}, comp x = comp y → baseD x = baseD y :=
    fun h => congrArg baseDOfV (hrepV_eq h)
  have hex_idx : ∀ (i : Fin e), f i ≠ 2 → ∃ k < period (baseD (s i)), (g^[k] (baseD (s i))).1.2 = i := by
    intro i hfi
    let d₀ := baseD (s i)
    have hcomp_d0 : comp d₀.1.1 = comp (s i) := by
      have hreach : Relation.ReflTransGen (adjE s t f) (s i) d₀.1.1 :=
        (Finset.mem_filter.mp (hrepV_mem (s i))).2
      exact (hcomp_eq hreach).symm
    have hs_in : s i ∈ comp d₀.1.1 := by
      rw [hcomp_d0]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    rw [← horbit_eq_comp d₀] at hs_in
    obtain ⟨k, _, hks⟩ := Finset.mem_image.mp hs_in
    let u := g^[k.1] d₀
    by_cases hiu : i = u.1.2
    · exact ⟨k.1, k.2, hiu.symm⟩
    · have hit : i = otherE u := by
        have hsp := hotherE_spec u
        exact huniq_otherE u.1.1 u.1.2 i (otherE u) u.2.2 u.2.1
          hiu (hks ▸ Or.inl rfl) hfi hsp.1 hsp.2.1 hsp.2.2
      let k' : ℕ := (k.1 + period d₀ - 1) % period d₀
      obtain ⟨hk'lt, _, _, he_k'⟩ := hprev d₀ k
      exact ⟨k', hk'lt, he_k'.trans hit.symm⟩
  let edgeIdx (i : Fin e) : ℕ :=
    if h : f i ≠ 2 then Classical.choose (hex_idx i h) else 0
  have hedgeIdx_eq : ∀ (i : Fin e) (hfi : f i ≠ 2) (k : ℕ),
      k < period (baseD (s i)) → (g^[k] (baseD (s i))).1.2 = i → edgeIdx i = k := by
    intro i hfi k hk hek
    dsimp [edgeIdx]
    rw [dif_pos hfi]
    have hsp := Classical.choose_spec (hex_idx i hfi)
    exact he_inj (baseD (s i)) _ k hsp.1 hk (hsp.2.trans hek.symm)
  let c : Fin e → Fin 3 := fun i =>
    if f i = 2 then 2 else if edgeIdx i % 2 = 0 then 0 else 1
  refine ⟨c, ?_⟩
  intro x i j hij hi hj
  by_cases hfi : f i = 2
  · by_cases hfj : f j = 2
    · exfalso
      let I2 := Finset.univ.filter (fun k => incident s t x k ∧ f k = 2)
      have hsub : ({i, j} : Finset (Fin e)) ⊆ I2 := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption, by assumption⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hij] at hle
      have h1 : I2.card = 1 := (degree_split s t loop cub f hf flow x).1
      omega
    · dsimp [c]
      rw [if_pos hfi, if_neg hfj]
      split_ifs <;> decide
  · by_cases hfj : f j = 2
    · dsimp [c]
      rw [if_neg hfi, if_pos hfj]
      split_ifs <;> decide
    · have hci : comp (s i) = comp x := by
        rcases hi with hs | ht
        · rw [hs]
        · exact hcomp_eq (Relation.ReflTransGen.single ⟨i, hfi, Or.inl ⟨rfl, ht⟩⟩)
      have hcj : comp (s j) = comp x := by
        rcases hj with hs | ht
        · rw [hs]
        · exact hcomp_eq (Relation.ReflTransGen.single ⟨j, hfj, Or.inl ⟨rfl, ht⟩⟩)
      have hbi : baseD (s i) = baseD x := hbaseD_eq hci
      have hbj : baseD (s j) = baseD x := hbaseD_eq hcj
      let d₀ := baseD x
      have hcomp_d0 : comp d₀.1.1 = comp x := by
        have hreach : Relation.ReflTransGen (adjE s t f) x d₀.1.1 :=
          (Finset.mem_filter.mp (hrepV_mem x)).2
        exact (hcomp_eq hreach).symm
      have hx_in : x ∈ comp d₀.1.1 := by
        rw [hcomp_d0]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      rw [← horbit_eq_comp d₀] at hx_in
      obtain ⟨k, _, hkx⟩ := Finset.mem_image.mp hx_in
      let u := g^[k.1] d₀
      let k' : ℕ := (k.1 + period d₀ - 1) % period d₀
      obtain ⟨hk'lt, _, _, he_k'⟩ := hprev d₀ k
      have hpar : k.1 % 2 ≠ k' % 2 := by
        obtain ⟨m, hm⟩ := hper_even d₀
        have hp := hper_pos d₀
        have hklt := k.2
        by_cases hk0 : k.1 = 0
        · have hk'eq : k' = period d₀ - 1 := by
            dsimp [k']
            rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hk0, hk'eq]
          omega
        · have hk'eq : k' = k.1 - 1 := by
            dsimp [k']
            rw [show k.1 + period d₀ - 1 = (k.1 - 1) + period d₀ by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hk'eq]
          omega
      have hboth : ∀ m : Fin e, incident s t x m → f m ≠ 2 → m = u.1.2 ∨ m = otherE u := by
        intro m hm hfm
        by_cases hmu : m = u.1.2
        · exact Or.inl hmu
        · right
          have hsp := hotherE_spec u
          exact huniq_otherE u.1.1 u.1.2 m (otherE u) u.2.2 u.2.1
            hmu (hkx ▸ hm) hfm hsp.1 hsp.2.1 hsp.2.2
      have hpar_ij : edgeIdx i % 2 ≠ edgeIdx j % 2 := by
        rcases hboth i hi hfi with hi1 | hi2 <;> rcases hboth j hj hfj with hj1 | hj2
        · exact (hij (hi1.trans hj1.symm)).elim
        · have hei : edgeIdx i = k.1 :=
            hedgeIdx_eq i hfi k.1 (hbi ▸ k.2) (by rw [hbi]; exact hi1.symm)
          have hej : edgeIdx j = k' :=
            hedgeIdx_eq j hfj k' (hbj ▸ hk'lt) (by rw [hbj]; exact he_k'.trans hj2.symm)
          rw [hei, hej]
          exact hpar
        · have hei : edgeIdx i = k' :=
            hedgeIdx_eq i hfi k' (hbi ▸ hk'lt) (by rw [hbi]; exact he_k'.trans hi2.symm)
          have hej : edgeIdx j = k.1 :=
            hedgeIdx_eq j hfj k.1 (hbj ▸ k.2) (by rw [hbj]; exact hj1.symm)
          rw [hei, hej]
          exact hpar.symm
        · exact (hij (hi2.trans hj2.symm)).elim
      dsimp [c]
      rw [if_neg hfi, if_neg hfj]
      by_cases hi2 : edgeIdx i % 2 = 0 <;> by_cases hj2 : edgeIdx j % 2 = 0
      · exact (hpar_ij (hi2.trans hj2.symm)).elim
      · simp [hi2, hj2]
      · simp [hi2, hj2]
      · exfalso
        have hi1 : edgeIdx i % 2 = 1 := by omega
        have hj1 : edgeIdx j % 2 = 1 := by omega
        exact hpar_ij (hi1.trans hj1.symm)

end Colouring

end OMA.H1Proof

theorem OMA.solution : OMA.R_arxiv_1909_09870_R1.H1 := by
  intro v e s t loop cub cut
  obtain ⟨f, hf, flow⟩ := OMA.H1Proof.exists_circulation s t cut
  exact OMA.H1Proof.colour_from_flow s t loop cub f hf flow
