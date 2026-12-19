import OMAStatements.S_mo_178643

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_178643_R1

open Equiv Filter Topology OMA.S_mo_178643

/-- A Klein-four quotient of an intermediate subgroup, with kernel containing the lower
endpoint, obstructs distributivity. -/
def H1 : Prop :=
  ∀ {M : Type} [Group M] {H G L : Subgroup M}
    (f : L →* Multiplicative (ZMod 2 × ZMod 2)),
    L ≤ G → H ≤ f.ker.map L.subtype → Function.Surjective f →
    ¬ IsDistribInterval H G

/-- The open counting step: at the dyadic cutoffs, the proportion of transitive classes
with a representative admitting no such Klein-four quotient tends to zero. -/
def H2 : Prop :=
  let exceptional (d : ℕ) : ℕ := Nat.card {c : ConjClass (d + 1) //
    ∃ G : Subgroup (Perm (Fin (d + 1))), Quotient.mk'' G = c ∧ IsTransitive G ∧
      ¬ ∃ (L : Subgroup (Perm (Fin (d + 1))))
          (f : L →* Multiplicative (ZMod 2 × ZMod 2)),
        L ≤ G ∧ pointStab G ≤ f.ker.map L.subtype ∧ Function.Surjective f}
  Tendsto (fun k : ℕ =>
    (∑ d ∈ Finset.range (2 ^ k), (exceptional d : ℝ)) /
      ∑ d ∈ Finset.range (2 ^ k), (T d : ℝ)) atTop (𝓝 0)

theorem klein_four_nondistributive :
    ¬ IsDistribInterval (⊥ : Subgroup (Multiplicative (ZMod 2 × ZMod 2))) ⊤ := by
  let V := Multiplicative (ZMod 2 × ZMod 2)
  let A : Subgroup V :=
    { carrier := {x | (Multiplicative.toAdd x).2 = 0}
      one_mem' := rfl
      mul_mem' := by
        intro a b ha hb
        change (Multiplicative.toAdd a).2 = 0 at ha
        change (Multiplicative.toAdd b).2 = 0 at hb
        change (Multiplicative.toAdd a).2 + (Multiplicative.toAdd b).2 = 0
        simp [ha, hb]
      inv_mem' := by
        intro a ha
        change (Multiplicative.toAdd a).2 = 0 at ha
        change -(Multiplicative.toAdd a).2 = 0
        simp [ha] }
  let B : Subgroup V :=
    { carrier := {x | (Multiplicative.toAdd x).1 = 0}
      one_mem' := rfl
      mul_mem' := by
        intro a b ha hb
        change (Multiplicative.toAdd a).1 = 0 at ha
        change (Multiplicative.toAdd b).1 = 0 at hb
        change (Multiplicative.toAdd a).1 + (Multiplicative.toAdd b).1 = 0
        simp [ha, hb]
      inv_mem' := by
        intro a ha
        change (Multiplicative.toAdd a).1 = 0 at ha
        change -(Multiplicative.toAdd a).1 = 0
        simp [ha] }
  let C : Subgroup V :=
    { carrier := {x | (Multiplicative.toAdd x).1 = (Multiplicative.toAdd x).2}
      one_mem' := rfl
      mul_mem' := by
        intro a b ha hb
        change (Multiplicative.toAdd a).1 = (Multiplicative.toAdd a).2 at ha
        change (Multiplicative.toAdd b).1 = (Multiplicative.toAdd b).2 at hb
        change (Multiplicative.toAdd a).1 + (Multiplicative.toAdd b).1 =
          (Multiplicative.toAdd a).2 + (Multiplicative.toAdd b).2
        rw [ha, hb]
      inv_mem' := by
        intro a ha
        change (Multiplicative.toAdd a).1 = (Multiplicative.toAdd a).2 at ha
        change -(Multiplicative.toAdd a).1 = -(Multiplicative.toAdd a).2
        rw [ha] }
  have hAB : A ⊓ B = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    rcases (Subgroup.mem_inf.mp hx) with ⟨ha, hb⟩
    exact Subgroup.mem_bot.mpr (Prod.ext hb ha)
  have hAC : A ⊓ C = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    rcases (Subgroup.mem_inf.mp hx) with ⟨ha, hc⟩
    change (Multiplicative.toAdd x).2 = 0 at ha
    change (Multiplicative.toAdd x).1 = (Multiplicative.toAdd x).2 at hc
    exact Subgroup.mem_bot.mpr (Prod.ext (hc.trans ha) ha)
  let x : V := Multiplicative.ofAdd (1, 0)
  let y : V := Multiplicative.ofAdd (0, 1)
  let z : V := Multiplicative.ofAdd (1, 1)
  have hy : y ∈ B := rfl
  have hz : z ∈ C := rfl
  have hxy : y * z = x := by
    change ((0 : ZMod 2) + 1, (1 : ZMod 2) + 1) = (1, 0)
    exact Prod.ext (zero_add _) (by decide)
  have hj : x ∈ B ⊔ C := by
    rw [← hxy]
    have hB : B ≤ B ⊔ C := le_sup_left
    have hC : C ≤ B ⊔ C := le_sup_right
    exact (B ⊔ C).mul_mem (hB hy) (hC hz)
  have hx : x ∈ A ⊓ (B ⊔ C) := Subgroup.mem_inf.mpr ⟨rfl, hj⟩
  intro h
  have he := h A B C bot_le le_top bot_le le_top bot_le le_top
  rw [hAB, hAC, sup_idem] at he
  rw [he] at hx
  have hn : (1 : ZMod 2) = 0 := congrArg (fun v : V => (Multiplicative.toAdd v).1)
    (Subgroup.mem_bot.mp hx)
  exact one_ne_zero hn

/-- Prove the special case by taking inverse images of the three lines in the quotient. -/
theorem klein_four_section_obstruction : H1 := by
  intro M _ H G L f hLG hH hf hd
  apply klein_four_nondistributive
  intro a b c _ _ _ _ _ _
  have lower (s : Subgroup (Multiplicative (ZMod 2 × ZMod 2))) :
      H ≤ (s.comap f).map L.subtype := by
    apply hH.trans (Subgroup.map_mono ?_)
    intro x hx
    change f x ∈ s
    rw [MonoidHom.mem_ker.mp hx]
    exact s.one_mem
  have upper (s : Subgroup (Multiplicative (ZMod 2 × ZMod 2))) :
      (s.comap f).map L.subtype ≤ G := by
    rintro x ⟨y, _, rfl⟩
    exact hLG y.property
  have incl := L.subtype_injective
  apply Subgroup.comap_injective hf
  apply Subgroup.map_injective incl
  simpa only [Subgroup.comap_inf, ← Subgroup.comap_sup_eq f _ _ hf,
    Subgroup.map_inf _ _ _ incl, Subgroup.map_sup] using
    hd _ _ _ (lower a) (upper a) (lower b) (upper b) (lower c) (upper c)

theorem main : H1 → H2 → type_of% @OMA.S_mo_178643.main := by
  classical
  intro h₁ h₂
  let E (d : ℕ) := {c : ConjClass (d + 1) //
    ∃ G : Subgroup (Perm (Fin (d + 1))), Quotient.mk'' G = c ∧ IsTransitive G ∧
      ¬ ∃ (L : Subgroup (Perm (Fin (d + 1))))
          (f : L →* Multiplicative (ZMod 2 × ZMod 2)),
        L ≤ G ∧ pointStab G ≤ f.ker.map L.subtype ∧ Function.Surjective f}
  have hcount (d : ℕ) : D d ≤ Nat.card (E d) := by
    unfold D
    let F (x : {c : ConjClass (d + 1) //
        ∃ G : Subgroup (Perm (Fin (d + 1))), Quotient.mk'' G = c ∧ IsTransitive G ∧
          IsDistribInterval (pointStab G) G}) : E d := ⟨x.val, by
      obtain ⟨G, hG, htrans, hd⟩ := x.property
      refine ⟨G, hG, htrans, ?_⟩
      rintro ⟨L, f, hLG, hH, hf⟩
      exact h₁ f hLG hH hf hd⟩
    apply Nat.card_le_card_of_injective F
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : E d => z.val) h
  let q (k : ℕ) : ℝ := (∑ d ∈ Finset.range (2 ^ k), (Nat.card (E d) : ℝ)) /
    ∑ d ∈ Finset.range (2 ^ k), (T d : ℝ)
  have hq : Tendsto q atTop (𝓝 0) := h₂
  have hle (k : ℕ) : p (2 ^ k) ≤ q k := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Finset.sum_le_sum (fun d _ => by exact_mod_cast hcount d)
  have hfreq (ε : ℝ) (hε : 0 < ε) : ∃ᶠ n in atTop, p n ≤ ε := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hq.eventually_le_const hε)
    refine frequently_atTop.mpr (fun N => ?_)
    let k := max N K
    exact ⟨2 ^ k, (le_max_left N K).trans k.lt_two_pow_self.le,
      (hle k).trans (hK k (le_max_right N K))⟩
  have hn : ∀ᶠ n in atTop, 0 ≤ p n := Eventually.of_forall (fun n => by
    unfold p
    positivity)
  have hlower : 0 ≤ liminf p atTop :=
    le_liminf_of_le (IsCoboundedUnder.of_frequently_le (hfreq 1 zero_lt_one)) hn
  have hzero : liminf p atTop = 0 := by
    refine le_antisymm (le_of_not_gt ?_) hlower
    intro hpos
    have hh := liminf_le_of_frequently_le (hfreq _ (half_pos hpos))
      (isBoundedUnder_of_eventually_ge hn)
    linarith
  have heq (n : ℕ) : alphaSeq n = 0 := by
    unfold alphaSeq
    simpa only [Nat.add_comm (n + 1)] using (liminf_nat_add p (n + 1)).trans hzero
  change Tendsto alphaSeq atTop (𝓝 0)
  rw [show alphaSeq = (fun _ : ℕ => (0 : ℝ)) from funext heq]
  exact tendsto_const_nhds

end OMA.R_mo_178643_R1
