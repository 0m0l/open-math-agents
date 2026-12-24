import OMAStatements.S_mo_218459
import Mathlib

-- Problem: mo-218459
-- Upstream: https://mathoverflow.net/questions/218459
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_218459
open OMA.S_mo_218459

variable {G H : Type} (A : AbGroup G)

lemma restore (x y : G) : A.add (A.sub x y) y = x := by
  unfold AbGroup.sub
  rw [A.add_assoc, A.add_left_neg, A.add_comm, A.zero_add]

lemma cancel {x y z : G} (h : A.add x z = A.add y z) : x = y := by
  have e := congrArg (fun t => A.add (A.neg z) t) h
  change A.add _ (A.add x z) = A.add _ (A.add y z) at e
  rwa [A.add_comm x z, A.add_comm y z, ← A.add_assoc, ← A.add_assoc,
    A.add_left_neg, A.zero_add, A.zero_add] at e

variable {A} {B : AbGroup H} (f : AbHom A B)

lemma diff (x y : G) : f.toFun (A.sub x y) = B.zero ↔ f.toFun x = f.toFun y := by
  have h := f.map_add (A.sub x y) y
  rw [restore] at h
  constructor
  · intro e
    rwa [e, B.zero_add] at h
  · intro e
    apply cancel B (z := f.toFun y)
    rw [← h, B.zero_add, e]

lemma mz : f.toFun A.zero = B.zero := by
  apply cancel B (z := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, B.zero_add]

lemma level {Mt Dt Ft : Type} {M : AbGroup Mt} {D : AbGroup Dt} {F : AbGroup Ft}
    (p : MerkurjevFiltration M D F) (n : Nat) :
    (∀ x, (p.Mfilt n).mem x → (p.boundary.toFun x = D.zero ↔ (p.Mfilt 0).mem x)) ∧
    (∀ y, (p.Dfilt n).mem y →
      (p.norm.toFun y = F.zero ↔ ∃ x, (p.Mfilt n).mem x ∧ p.boundary.toFun x = y)) := by
  induction n with
  | zero =>
    constructor
    · exact fun x hx => ⟨fun _ => hx, p.boundary_zero_M0 x⟩
    · intro y hy
      constructor
      · intro h
        exact ⟨M.zero, (p.Mfilt 0).zero_mem, (mz p.boundary).trans (p.D0_exact y hy h).symm⟩
      · rintro ⟨x, _, rfl⟩
        exact p.weil_recip x
  | succ n ih =>
    constructor
    · intro x hx
      refine ⟨fun h => ?_, p.boundary_zero_M0 x⟩
      have hd : (p.Dfilt n).mem (p.boundary.toFun x) := h.symm ▸ (p.Dfilt n).zero_mem
      exact (ih.1 x (p.prop46_4_inj n x hx hd)).mp h
    · intro y hy
      constructor
      · intro h
        obtain ⟨x, hx, hr⟩ := p.prop46_4_surj n y hy
        obtain ⟨z, hz, he⟩ := (ih.2 _ hr).mp
          ((diff p.norm _ _).mpr (h.trans (p.weil_recip x).symm))
        refine ⟨M.add z x, (p.Mfilt (n+1)).add_mem (p.M_mono n z hz) hx, ?_⟩
        rw [p.boundary.map_add, he, restore]
      · rintro ⟨x, _, rfl⟩
        exact p.weil_recip x

def groupOf (X : Type) [AddCommGroup X] : AbGroup X where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  add_comm := add_comm

abbrev X := Int × (Nat → Int)

def exampleFiltration : MerkurjevFiltration (groupOf X) (groupOf X) (groupOf Int) where
  Mfilt _ := ⟨fun _ => True, trivial, fun _ _ => trivial, fun _ => trivial⟩
  Dfilt _ := ⟨fun y => y.2 = 0, rfl, by
    intro x y hx hy
    change x.2 + y.2 = 0
    rw [hx, hy, zero_add], by
    intro x hx
    change -x.2 = 0
    rw [hx, neg_zero]⟩
  M_mono _ _ h := h
  D_mono _ _ h := h
  boundary := ⟨fun _ => 0, fun _ _ => (zero_add (0 : X)).symm⟩
  norm := ⟨Prod.fst, fun _ _ => rfl⟩
  boundary_preserves _ _ _ := rfl
  boundary_zero_M0 _ _ := rfl
  weil_recip _ := rfl
  D0_exact _ h e := Prod.ext e h
  prop46_4_inj _ _ h _ := h
  prop46_4_surj _ y h := by
    refine ⟨0, trivial, ?_⟩
    change y.2 + -(0 : Nat → Int) = 0
    change y.2 = 0 at h
    rw [h, neg_zero, zero_add]

end OMA.Aux_mo_218459

open OMA.S_mo_218459 OMA.Aux_mo_218459

theorem OMA.solution : type_of% @OMA.S_mo_218459.main := by
  refine ⟨?_, fun p n => level p n, ?_, ?_⟩
  · intro U V W R S T K a₀ a a₁ b₀ b b₁ c d
    have lift (sur : ∀ z, ∃ w, d.dGrad.toFun w = z) (y : S) :
        ∃ r x, d.bot.incl.toFun r = b.sub y (d.dCurr.toFun x) := by
      obtain ⟨w, hw⟩ := sur (d.bot.proj.toFun y)
      obtain ⟨x, hx⟩ := d.top.proj_surj w
      have h := (diff d.bot.proj y (d.dCurr.toFun x)).mpr (by
        rw [d.comm_right, hx, hw])
      obtain ⟨r, hr⟩ := (d.bot.exact_mid _).mp h
      exact ⟨r, x, hr⟩
    have descend (inj : ∀ u v, d.dGrad.toFun u = d.dGrad.toFun v → u = v)
        (x : V) (r : R) (h : d.dCurr.toFun x = d.bot.incl.toFun r) :
        ∃ u, d.top.incl.toFun u = x ∧ d.dPrev.toFun u = r := by
      have e : d.top.proj.toFun x = a₁.zero := by
        apply inj
        rw [← d.comm_right, mz d.dGrad]
        exact (d.bot.exact_mid _).mpr ⟨r, h.symm⟩
      obtain ⟨u, hu⟩ := (d.top.exact_mid _).mp e
      refine ⟨u, hu, d.bot.incl_inj _ _ ?_⟩
      rw [← d.comm_left, hu, h]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro prev sur y
      constructor
      · intro hy
        obtain ⟨r, x, hr⟩ := lift sur y
        have hn : d.norm.toFun (d.bot.incl.toFun r) = c.zero := by
          rw [hr, diff, hy, d.weil_recip]
        obtain ⟨u, hu⟩ := (prev r).mp hn
        refine ⟨a.add (d.top.incl.toFun u) x, ?_⟩
        rw [d.dCurr.map_add, d.comm_left, hu, hr, restore]
      · rintro ⟨x, rfl⟩
        exact d.weil_recip x
    · intro prev inj x y h
      obtain ⟨u, hu, he⟩ := descend inj (a.sub x y) b₀.zero
        (((diff d.dCurr x y).mpr h).trans (mz d.bot.incl).symm)
      have eu := prev u a₀.zero (he.trans (mz d.dPrev).symm)
      rw [eu, mz] at hu
      rw [← restore a x y, ← hu, a.zero_add]
    · intro sur y
      obtain ⟨r, x, hr⟩ := lift sur y
      refine ⟨r, x, cancel b (z := d.bot.incl.toFun r) ?_⟩
      rw [restore, b.add_comm, hr, restore]
    · intro inj r
      constructor
      · rintro ⟨x, h⟩
        obtain ⟨u, _, hu⟩ := descend inj x r h
        exact ⟨u, hu⟩
      · rintro ⟨u, rfl⟩
        exact ⟨_, d.comm_left u⟩
  · intro U V W m d f p hm hd
    constructor
    · intro x
      obtain ⟨n, hn⟩ := hm x
      exact (level p n).1 x hn
    · intro y
      obtain ⟨n, hn⟩ := hd y
      constructor
      · intro h
        obtain ⟨x, _, hx⟩ := ((level p n).2 y hn).mp h
        exact ⟨x, hx⟩
      · rintro ⟨x, rfl⟩
        exact p.weil_recip x
  · refine ⟨_, _, _, exampleFiltration, ⟨(1, 0), ?_⟩, ⟨(1, 0), trivial, ?_⟩⟩
    · exact one_ne_zero (α := Int)
    · intro h
      exact one_ne_zero (α := Int) (congrArg Prod.fst h)
