import OMAStatements.S_mo_208045
import Mathlib.Algebra.Group.Basic

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_208045_R1

open OMA.S_mo_208045

/-- A nilpotent group has no nonidentity element in its perfect radical. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], IsNilpotentGroup G →
    ∀ g : G, (perfectRadical G).mem g → g = 1

/-- The complementary group and module theory, independently of bar homology. -/
def H2 : Prop :=
  (∀ (G : Type) [Group G],
    IsPerfect (perfectRadical G) ∧
    ∀ q : QuillenPi1 G, (perfectRadical (QuillenPi1 G)).mem q → q = 1) ∧
  (∀ (Q : Type) [Group Q] (M : Type) [AddCommGroup M] (α : AddActionGroup Q M),
    IsNilpotentAction α ↔ HasCentralFiltration α) ∧
  (∀ (P : Type) [Group P], IsPerfect (topSubgroup P) →
    ∀ (M : Type) [AddCommGroup M] (α : AddActionGroup P M),
      IsNilpotentAction α → ∀ (p : P) (m : M), α.act p m = m)

/-- Inner automorphisms are invisible on the radical's homology, and a perfect
radical has zero first homology. -/
def H3 : Prop :=
  (∀ (G : Type) [Group G] (g p : G), (perfectRadical G).mem p →
    (∀ h : G, (perfectRadical G).mem h → g * h * g⁻¹ = p * h * p⁻¹) →
    ∀ (n : Nat) (x : GroupHomology (SubgroupCarrier (perfectRadical G)) n),
      (conjHomologyAction G n).act g x = x) ∧
  (∀ (G : Type) [Group G], IsPerfect (perfectRadical G) →
    ∀ x : GroupHomology (SubgroupCarrier (perfectRadical G)) 1, x = 0)

/-- A counterexample can be witnessed on the even-parity plane in the
three-factor permutation module over `𝔽₂`, by two homology classes `x` and `y`. -/
def H4 : Prop :=
  ∃ (G : Type) (_ : Group G),
    (∀ a b : QuillenPi1 G, a * b = b * a) ∧
    ∃ (g : G) (x y : GroupHomology (SubgroupCarrier (perfectRadical G)) 2),
      x ≠ 0 ∧ x + x = 0 ∧ y + y = 0 ∧
      (conjHomologyAction G 2).act g x = y ∧
      (conjHomologyAction G 2).act g y = x + y

private theorem perfect_le_lcs {G : Type} [Group G] (K : Subgroup' G)
    (hK : IsPerfect K) (n : Nat) :
    ∀ x : G, K.mem x → (lowerCentralSeries G n).mem x := by
  induction n with
  | zero => intro x hx; trivial
  | succ n ih =>
    intro x hx
    have hx' := hK x hx
    clear hx
    change GenClosure (fun z : G => ∃ a b : G, K.mem a ∧ K.mem b ∧
      z = a * b * a⁻¹ * b⁻¹) x at hx'
    induction hx' with
    | of h =>
      rcases h with ⟨a, b, _, hb, rfl⟩
      exact GenClosure.of ⟨a, b, trivial, ih b hb, rfl⟩
    | one => exact (lowerCentralSeries G (n + 1)).one_mem
    | mul _ _ ha hb => exact (lowerCentralSeries G (n + 1)).mul_mem ha hb
    | inv _ ha => exact (lowerCentralSeries G (n + 1)).inv_mem ha

/-- Proof of the special case, without any of the complementary hypotheses. -/
theorem nilpotent_has_trivial_perfect_radical : H1 := by
  intro G _ hG x hx
  obtain ⟨c, hc⟩ := hG
  change GenClosure (fun z : G => ∃ K : Subgroup' G, IsPerfect K ∧ K.mem z) x at hx
  induction hx with
  | of h =>
    rcases h with ⟨K, hK, hxK⟩
    exact hc _ (perfect_le_lcs K hK c _ hxK)
  | one => rfl
  | mul _ _ ha hb => rw [ha, hb, one_mul]
  | inv _ ha => rw [ha, inv_one]

private theorem mem_radical_of_perfect {G : Type} [Group G] (K : Subgroup' G)
    (hK : IsPerfect K) (x : G) (hx : K.mem x) : (perfectRadical G).mem x :=
  GenClosure.of ⟨K, hK, hx⟩

private theorem quotient_lcs_lift (G : Type) [Group G] (n : Nat) (q : QuillenPi1 G)
    (hq : (lowerCentralSeries (QuillenPi1 G) n).mem q) :
    ∃ g : G, (lowerCentralSeries G n).mem g ∧
      Quotient.mk (cosetSetoid (perfectRadical G)) g = q := by
  induction n generalizing q with
  | zero =>
    revert hq
    refine Quotient.inductionOn q ?_
    intro g _
    exact ⟨g, trivial, rfl⟩
  | succ n ih =>
    change GenClosure (fun z : QuillenPi1 G => ∃ a b : QuillenPi1 G,
      (topSubgroup (QuillenPi1 G)).mem a ∧ (lowerCentralSeries (QuillenPi1 G) n).mem b ∧
      z = a * b * a⁻¹ * b⁻¹) q at hq
    induction hq with
    | of h =>
      rcases h with ⟨a, b, _, hb, rfl⟩
      obtain ⟨v, hv, rfl⟩ := ih b hb
      refine Quotient.inductionOn a ?_
      intro u
      exact ⟨u * v * u⁻¹ * v⁻¹, GenClosure.of ⟨u, v, trivial, hv, rfl⟩, rfl⟩
    | one => exact ⟨1, (lowerCentralSeries G (n + 1)).one_mem, rfl⟩
    | mul _ _ ha hb =>
      obtain ⟨a, ha', rfl⟩ := ha
      obtain ⟨b, hb', rfl⟩ := hb
      exact ⟨a * b, (lowerCentralSeries G (n + 1)).mul_mem ha' hb', rfl⟩
    | inv _ ha =>
      obtain ⟨a, ha', rfl⟩ := ha
      exact ⟨a⁻¹, (lowerCentralSeries G (n + 1)).inv_mem ha', rfl⟩

private theorem quotient_nilpotent (G : Type) [Group G] (hG : IsNilpotentGroup G) :
    IsNilpotentGroup (QuillenPi1 G) := by
  obtain ⟨n, hn⟩ := hG
  refine ⟨n, fun q hq => ?_⟩
  obtain ⟨g, hg, rfl⟩ := quotient_lcs_lift G n q hq
  rw [hn g hg]
  rfl

private theorem abelian_nilpotent (Q : Type) [Group Q]
    (hQ : ∀ a b : Q, a * b = b * a) : IsNilpotentGroup Q := by
  refine ⟨1, fun q hq => ?_⟩
  change GenClosure (fun z : Q => ∃ a b : Q,
    (topSubgroup Q).mem a ∧ (topSubgroup Q).mem b ∧ z = a * b * a⁻¹ * b⁻¹) q at hq
  induction hq with
  | of h =>
    rcases h with ⟨a, b, _, _, rfl⟩
    rw [hQ a b, mul_assoc b a a⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
  | one => rfl
  | mul _ _ ha hb => rw [ha, hb, one_mul]
  | inv _ ha => rw [ha, inv_one]

private theorem action_nilpotent_of_trivial {Q M : Type} [Group Q] [AddCommGroup M]
    (α : AddActionGroup Q M) (h : ∀ q m, α.act q m = m) : IsNilpotentAction α := by
  refine ⟨1, fun m hm => ?_⟩
  change AddGenClosure (fun z : M => ∃ (q : Q) (x : M),
    (topAddSubgroup M).mem x ∧ z = α.act q x - x) m at hm
  induction hm with
  | of hz => rcases hz with ⟨q, x, _, rfl⟩; rw [h q x, sub_self]
  | zero => rfl
  | add _ _ ha hb => rw [ha, hb, add_zero]
  | neg _ ha => rw [ha, neg_zero]

private theorem not_nilpotent_of_plane {Q M : Type} [Group Q] [AddCommGroup M]
    (α : AddActionGroup Q M) (g : Q) (x y : M)
    (h₀ : x ≠ 0) (hxx : x + x = 0) (hyy : y + y = 0)
    (hx : α.act g x = y) (hy : α.act g y = x + y) : ¬ IsNilpotentAction α := by
  have hneg (z : M) (hz : z + z = 0) : -z = z := by
    calc
      -z = -z + (z + z) := by rw [hz, add_zero]
      _ = z := by rw [← add_assoc, neg_add_cancel, zero_add]
  have dx : α.act g x - x = x + y := by
    rw [hx, sub_eq_add_neg, hneg x hxx, add_comm]
  have dy : α.act g y - y = x := by
    rw [hy, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
  have dxy : α.act g (x + y) - (x + y) = y := by
    rw [α.act_add, hx, hy, sub_eq_add_neg, neg_add_rev, hneg x hxx, hneg y hyy]
    calc
      y + (x + y) + (y + x) = (y + y) + (y + (x + x)) := by ac_rfl
      _ = y := by rw [hxx, hyy, add_zero, zero_add]
  have hmem : ∀ n : Nat, (modLCS α n).mem x ∧ (modLCS α n).mem y ∧
      (modLCS α n).mem (x + y) := by
    intro n
    induction n with
    | zero => exact ⟨trivial, trivial, trivial⟩
    | succ n ih =>
      exact ⟨AddGenClosure.of ⟨g, y, ih.2.1, dy.symm⟩,
        AddGenClosure.of ⟨g, x + y, ih.2.2, dxy.symm⟩,
        AddGenClosure.of ⟨g, x, ih.1, dx.symm⟩⟩
  rintro ⟨n, hn⟩
  exact h₀ (hn x (hmem n).1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_208045.main := by
  intro h1 h2 h3 h4
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  obtain ⟨hrad, hfil, hrig⟩ := h2
  obtain ⟨hinner, hfirst⟩ := h3
  refine ⟨?_, ?_, hfil, ?_, ?_, ?_, ?_⟩
  · intro G _
    exact ⟨(hrad G).1, mem_radical_of_perfect, (hrad G).2⟩
  · intro G _
    exact ⟨fun n p hp x => hinner G p p hp (fun _ _ => rfl) n x,
      hfirst G (hrad G).1⟩
  · constructor
    · intro G _ hG
      have htriv := h1 G hG
      refine ⟨htriv, quotient_nilpotent G hG, fun n => ?_⟩
      apply action_nilpotent_of_trivial
      intro g x
      apply hinner G g 1 (perfectRadical G).one_mem _ n x
      intro h hh
      simp [htriv h hh]
    · intro G _ hG
      have hall : ∀ g : G, (perfectRadical G).mem g :=
        fun g => mem_radical_of_perfect (topSubgroup G) hG g trivial
      have hq : ∀ q : QuillenPi1 G, q = 1 := by
        intro q
        refine Quotient.inductionOn q ?_
        intro g
        change Quotient.mk (cosetSetoid (perfectRadical G)) g =
          Quotient.mk (cosetSetoid (perfectRadical G)) 1
        apply Quotient.sound
        exact hall _
      refine ⟨hq, abelian_nilpotent _ (fun a b => (hq (a * b)).trans (hq (b * a)).symm),
        fun n => action_nilpotent_of_trivial _ (fun g x => ?_)⟩
      exact hinner G g g (hall g) (fun _ _ => rfl) n x
  · intro G _ hQ hG
    have ha (n : Nat) (g : G) (x : GroupHomology (SubgroupCarrier (perfectRadical G)) n) :
        (conjHomologyAction G n).act g x = x := by
      obtain ⟨p, hp, hc⟩ := hG g
      exact hinner G g p hp hc n x
    exact ⟨ha, hQ, fun n => action_nilpotent_of_trivial _ (ha n)⟩
  · intro P _ hP M _ α
    exact ⟨hrig P hP M α, action_nilpotent_of_trivial α⟩
  · obtain ⟨G, inst, hab, g, x, y, h₀, hxx, hyy, hx, hy⟩ := h4
    have hnot := not_nilpotent_of_plane (conjHomologyAction G 2) g x y h₀ hxx hyy hx hy
    exact ⟨G, inst, hab, abelian_nilpotent _ hab, hnot, fun hb => hnot (hb.2 2)⟩

end OMA.R_mo_208045_R1
