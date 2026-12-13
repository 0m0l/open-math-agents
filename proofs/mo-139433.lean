import OMAStatements.S_mo_139433
import Mathlib

namespace OMA.P_mo_139433
open OMA.S_mo_139433
open Set Filter
open scoped Topology

noncomputable section

def act (g : ℤ) (x : OnePoint ℤ) : OnePoint ℤ := OnePoint.map (fun n : ℤ => g + n) x

def FF (n : ℕ) : Finset ℤ := Finset.Icc 0 (n : ℤ)

lemma tally_eq_card {G : Type} (s : Finset G) (p : G → Prop) [DecidablePred p] :
    tally s p = (s.filter p).card := by
  unfold tally; convert rfl

lemma card_FF (n : ℕ) : ((FF n).card : ℝ) = n + 1 := by
  have h : ((FF n).card : ℤ) = n + 1 := by
    simp only [FF, Int.card_Icc]; omega
  have := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at this
  exact this

lemma tally_FF (g : ℤ) (n : ℕ) (hn : |g| ≤ n) :
    ((tally (FF n) (fun a => -g + a ∈ FF n) : ℕ) : ℤ) = n + 1 - |g| := by
  classical
  rw [tally_eq_card]
  rcases le_or_gt 0 g with hg | hg
  · have : (FF n).filter (fun a => -g + a ∈ FF n) = Finset.Icc g n := by
      ext a; simp only [FF, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [this, Int.card_Icc, abs_of_nonneg hg]
    rw [abs_of_nonneg hg] at hn
    omega
  · have : (FF n).filter (fun a => -g + a ∈ FF n) = Finset.Icc 0 (n + g) := by
      ext a; simp only [FF, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [this, Int.card_Icc, abs_of_neg hg]
    rw [abs_of_neg hg] at hn
    omega

lemma folner : Folner FF := by
  refine ⟨fun n => ⟨0, by simp [FF]⟩, fun g => ?_⟩
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) - (|g| : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (|g| : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub this
    simpa using this
  refine hlim.congr' ?_
  rw [EventuallyEq, eventually_atTop]
  refine ⟨g.natAbs, fun n hn => ?_⟩
  have hn' : |g| ≤ (n : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hn
  have h1 := tally_FF g n hn'
  have h2 : ((tally (FF n) (fun a => -g + a ∈ FF n) : ℕ) : ℝ) = n + 1 - |(g : ℝ)| := by
    have := congrArg (Int.cast : ℤ → ℝ) h1
    push_cast at this
    exact this
  rw [h2, card_FF]
  have : (0 : ℝ) < n + 1 := by positivity
  field_simp

def AA : Set (OnePoint ℤ) := {OnePoint.some (0 : ℤ), OnePoint.some (1 : ℤ)}

lemma tally_le (n : ℕ) (x : OnePoint ℤ) : tally (FF n) (fun g => act g x ∈ AA) ≤ 2 := by
  classical
  rw [tally_eq_card]
  induction x using OnePoint.rec with
  | infty =>
    have : (FF n).filter (fun g => act g OnePoint.infty ∈ AA) = ∅ := by
      ext a; simp [act, AA]
    rw [this]; simp
  | coe k =>
    have : (FF n).filter (fun g => act g (OnePoint.some k) ∈ AA) ⊆ {-k, 1 - k} := by
      intro a ha
      simp only [Finset.mem_filter, act, AA, OnePoint.map_some, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases ha.2 with h | h
      · left; have := OnePoint.coe_injective h; omega
      · right; have := OnePoint.coe_injective h; omega
    exact (Finset.card_le_card this).trans (Finset.card_le_two)

lemma capacity_zero : capacity act FF AA = 0 := by
  unfold capacity
  apply Tendsto.limsup_eq
  have hup : Tendsto (fun n : ℕ => (2 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => ?_) (fun n => ?_)
  · positivity
  · simp only
    rw [card_FF]
    have hs : sSup (range (fun x => tally (FF n) (fun g => act g x ∈ AA))) ≤ 2 := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨x, rfl⟩
      exact tally_le n x
    have hs' : ((sSup (range (fun x => tally (FF n) (fun g => act g x ∈ AA))) : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast hs
    have : (0 : ℝ) < n + 1 := by positivity
    rw [div_le_iff₀ this]
    calc _ ≤ (2 : ℝ) := hs'
      _ = 2 * (1 / ((n : ℝ) + 1)) * (n + 1) := by field_simp

end

end OMA.P_mo_139433

open OMA.P_mo_139433 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139433.main) := by
  intro h
  have h0 : ∀ x, act 0 x = x := by
    intro x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe k => simp [act]
  have hadd : ∀ g h x, act (g + h) x = act g (act h x) := by
    intro g h x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe k => simp [act, add_assoc]
  have hcont : ∀ g, Continuous (act g) := by
    intro g
    exact (Homeomorph.addLeft g).onePointCongr.continuous
  have hA : IsClosed AA := by unfold AA; exact ((Set.finite_singleton _).insert _).isClosed
  have hT := h ℤ (OnePoint ℤ) act h0 hadd hcont FF folner AA hA capacity_zero
  have hU : IsOpen ({OnePoint.some (0 : ℤ)} : Set (OnePoint ℤ)) := by
    have := (OnePoint.isOpen_image_coe (s := ({(0 : ℤ)} : Set ℤ))).mpr (isOpen_discrete _)
    simpa using this
  obtain ⟨m, V, g, _, hcov, himg, hdisj⟩ := hT _ hU ⟨_, rfl⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (by simp [AA] : OnePoint.some (0 : ℤ) ∈ AA))
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov (by simp [AA] : OnePoint.some (1 : ℤ) ∈ AA))
  have hi' : act (g i) (OnePoint.some 0) ∈ ({OnePoint.some (0 : ℤ)} : Set (OnePoint ℤ)) :=
    himg i ⟨_, hi, rfl⟩
  have hj' : act (g j) (OnePoint.some 1) ∈ ({OnePoint.some (0 : ℤ)} : Set (OnePoint ℤ)) :=
    himg j ⟨_, hj, rfl⟩
  by_cases hij : i = j
  · subst hij
    simp only [act, OnePoint.map_some, Set.mem_singleton_iff] at hi' hj'
    have a1 := OnePoint.coe_injective hi'
    have a2 := OnePoint.coe_injective hj'
    omega
  · exact Set.disjoint_left.mp (hdisj hij) ⟨_, hi, (Set.mem_singleton_iff.mp hi').trans rfl⟩
      ⟨_, hj, (Set.mem_singleton_iff.mp hj')⟩
