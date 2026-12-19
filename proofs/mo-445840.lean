import OMAStatements.S_mo_445840
import Mathlib

open OMA.S_mo_445840 Filter Set Topology

namespace Aux445840

abbrev C := ℕ → Bool

lemma bp {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {s : Set X} (hs : MeasurableSet s) : HasBaireProperty s := by
  obtain ⟨u, hu, he⟩ := hs.residualEq_isOpen
  refine ⟨u, hu, ?_⟩
  filter_upwards [he] with x hx
  simp [show x ∈ s ↔ x ∈ u from Iff.of_eq hx]

lemma toBaire {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {E : Setoid X} {F : Setoid Y} (h : BorelReducible E F) : BaireReducible E F := by
  obtain ⟨g, hg, hr⟩ := h
  exact ⟨g, fun _ ho => bp (hg ho.measurableSet), hr⟩

lemma inj {X Y : Type*} {E : Setoid X} {F : Setoid Y} {g : X → Y}
    (h : IsReduction E F g) : ∃ φ : Quotient E → Quotient F, Function.Injective φ := by
  refine ⟨Quotient.map g (fun {x y} => (h x y).mp), ?_⟩
  intro x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y => exact fun e => Quotient.sound ((h x y).mpr (Quotient.exact e))

lemma pull (g : C ≃ₜ C) {s : Set C} (hs : s ∈ residual C) :
    g ⁻¹' s ∈ residual C := by
  obtain ⟨t, ht, hg, hd⟩ := mem_residual.mp hs
  exact mem_residual.mpr ⟨_, preimage_mono ht, hg.preimage g.continuous, hd.preimage g.isOpenMap⟩

def flip (s : Finset ℕ) (x : C) : C := fun i => if i ∈ s then !(x i) else x i

lemma contFlip (s : Finset ℕ) : Continuous (flip s) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ s
  · simp only [flip, if_pos h]
    exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply i)
  · simp only [flip, if_neg h]
    exact continuous_apply i

def swap (s : Finset ℕ) : C ≃ₜ C where
  toFun := flip s
  invFun := flip s
  left_inv x := by ext i; by_cases h : i ∈ s <;> simp [flip, h]
  right_inv x := by ext i; by_cases h : i ∈ s <;> simp [flip, h]
  continuous_toFun := contFlip s
  continuous_invFun := contFlip s

lemma orbit (x y : C) {u : Set C} (hu : IsOpen u) (hy : y ∈ u) :
    ∃ s : Finset ℕ, swap s x ∈ u := by
  let S := fun n : ℕ => (Finset.range n).filter (fun i => x i ≠ y i)
  have ht : Tendsto (fun n => swap (S n) x) atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    change y i = flip (S n) x i
    simp only [flip, S, Finset.mem_filter, Finset.mem_range, hn, true_and]
    cases x i <;> cases y i <;> decide
  obtain ⟨n, hn⟩ := (ht.eventually (hu.eventually_mem hy)).exists
  exact ⟨S n, hn⟩

lemma ergodic (f : C → C) (hf : BaireMeasurable f)
    (hi : ∀ x y, E0.r x y → f x = f y) :
    ∃ y : C, {x | f x = y} ∈ residual C := by
  have bit (i : ℕ) : ∃ b : Bool, ∀ᶠ x in residual C, f x i = b := by
    let V : Set C := {z | z i = true}
    have hv : IsOpen V := (isOpen_discrete ({true} : Set Bool)).preimage (show Continuous (fun z : C => z i) from continuous_apply i)
    obtain ⟨u, hu, he⟩ := hf V hv
    have h : ∀ᶠ x in residual C, f x i = true ↔ x ∈ u := by
      filter_upwards [he] with x hx
      simp only [mem_compl_iff, mem_symmDiff, mem_preimage, V, mem_ofPred_eq] at hx
      tauto
    rcases u.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · refine ⟨false, ?_⟩
      filter_upwards [h] with x hx
      simpa using hx
    refine ⟨true, ?_⟩
    have ha : ∀ᶠ x in residual C, ∀ s : Finset ℕ, f (swap s x) i = true ↔ swap s x ∈ u :=
      eventually_countable_forall.mpr fun s => pull (swap s) h
    filter_upwards [ha] with x hx
    obtain ⟨s, hs⟩ := orbit x y hu hy
    have hr : E0.r x (swap s x) := by
      refine ⟨s.sup id + 1, fun n hn => ?_⟩
      have hn' : n ∉ s := fun hm => Nat.not_lt_of_ge (Finset.le_sup (f := id) hm) hn
      exact (if_neg hn').symm
    rw [hi _ _ hr]
    exact (hx s).mpr hs
  choose y hy using bit
  refine ⟨y, ?_⟩
  filter_upwards [eventually_countable_forall.mpr hy] with x hx
  exact funext hx

def invert : C ≃ₜ C where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  continuous_toFun := continuous_pi fun i =>
    (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i =>
    (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply i)

lemma impossible : ¬ BaireReducible E0 (EqSetoid C) := by
  rintro ⟨f, hf, hr⟩
  obtain ⟨y, hy⟩ := ergodic f hf (fun x z => (hr x z).mp)
  obtain ⟨x, hx, hz⟩ := (dense_of_mem_residual (inter_mem hy (pull invert hy))).nonempty
  change f x = y at hx
  change f (invert x) = y at hz
  obtain ⟨n, hn⟩ := (hr x (invert x)).mpr (hx.trans hz.symm)
  have he : x n = !(x n) := hn n le_rfl
  cases h : x n <;> simp [h] at he

lemma borel0 : BorelEquivRel C E0 := by
  change MeasurableSet {p : C × C | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → p.1 n = p.2 n}
  simp only [ofPred_exists, ofPred_forall]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet

def K : Set C := {x | ∀ i : ℕ, x (2*i) = false}

lemma closedK : IsClosed K := by
  unfold K
  rw [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_eq (continuous_apply _) continuous_const

lemma smallK : Kᶜ ∈ residual C := by
  apply residual_of_dense_open closedK.isOpen_compl
  intro x
  let z : ℕ → C := fun n i => if i < n then x i else true
  have ht : Tendsto z atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    exact (if_pos hn).symm
  apply mem_closure_of_tendsto ht
  exact Eventually.of_forall fun n h => by
    have := h n
    simp [z, show ¬ 2*n < n by omega] at this

def embed (x : C) : C := fun n => if n % 2 = 0 then false else x (n / 2)

lemma embedded (x : C) : embed x ∈ K := by
  intro i
  simp [embed]

lemma contEmbed : Continuous embed := by
  apply continuous_pi
  intro i
  by_cases h : i % 2 = 0
  · simp only [embed, if_pos h]
    exact continuous_const
  · simp only [embed, if_neg h]
    exact continuous_apply _

lemma embedRel (x y : C) : E0.r x y ↔ E0.r (embed x) (embed y) := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨2*N, fun n hn => ?_⟩
    simp [embed, hN (n/2) (by omega)]
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have h := hN (2*n+1) (by omega)
    simpa [embed, show (2*n+1)%2 ≠ 0 by omega, show (2*n+1)/2 = n by omega] using h

def R : Setoid C where
  r x y := x = y ∨ x ∈ K ∧ y ∈ K ∧ E0.r x y
  iseqv := by
    constructor
    · exact fun _ => Or.inl rfl
    · rintro x y (rfl | ⟨hx, hy, h⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy, hx, E0.symm h⟩
    · rintro x y z (rfl | ⟨hx, hy, h⟩) hz
      · exact hz
      rcases hz with rfl | ⟨_, hk, h'⟩
      · exact Or.inr ⟨hx, hy, h⟩
      · exact Or.inr ⟨hx, hk, E0.trans h h'⟩

lemma eqBorel : BorelEquivRel C (EqSetoid C) :=
  (isClosed_eq continuous_fst continuous_snd).measurableSet

lemma rBorel : BorelEquivRel C R := by
  have h : MeasurableSet K := closedK.measurableSet
  exact MeasurableSet.union eqBorel ((h.preimage measurable_fst).inter
    ((h.preimage measurable_snd).inter borel0))

noncomputable def rep (x : C) : C := (Quotient.mk R x).out

lemma repRed : IsReduction R (EqSetoid C) rep := by
  intro x y
  change R.r x y ↔ rep x = rep y
  constructor
  · exact fun h => congrArg Quotient.out (Quotient.sound h : Quotient.mk R x = Quotient.mk R y)
  · intro h
    apply Quotient.exact
    have e := congrArg (Quotient.mk R) h
    simpa [rep] using e

lemma repBaire : BaireMeasurable rep := by
  intro V hV
  refine ⟨V, hV, ?_⟩
  filter_upwards [smallK] with x hx
  have hr : R.r (rep x) x := Quotient.exact (Quotient.out_eq (Quotient.mk R x))
  have he : rep x = x := hr.resolve_right (fun h => hx h.2.1)
  simp [he]

lemma noBorel : ¬ BorelReducible R (EqSetoid C) := by
  rintro ⟨g, hg, hr⟩
  apply impossible
  apply toBaire
  refine ⟨g ∘ embed, hg.comp contEmbed.measurable, fun x y => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, ← hr, embedRel]
  constructor
  · exact fun h => Or.inr ⟨embedded x, embedded y, h⟩
  · rintro (h | h)
    · rw [h]
    · exact h.2.2

end Aux445840

open Aux445840

theorem OMA.solution : type_of% @OMA.S_mo_445840.main := by
  refine ⟨?_, ⟨ergodic, borel0, impossible, fun h => impossible (toBaire h)⟩,
    ⟨R, EqSetoid C, rBorel, eqBorel, ⟨rep, repBaire, repRed⟩, inj repRed, noBorel⟩⟩
  intro X Y _ _ _ _ _ _ E F h
  exact ⟨toBaire h, inj h.choose_spec.2⟩
