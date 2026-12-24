import OMAStatements.S_mo_485050
import Mathlib

-- Problem: mo-485050
-- Upstream: https://mathoverflow.net/questions/485050
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_485050

namespace OMA.Aux_mo_485050

variable {G : GroupData} {H K L : G.Carrier → Prop}

lemma inverse_eq (a b : G.Carrier) (h : G.mul a b = G.one) : G.inv a = b := by
  calc
    G.inv a = G.mul (G.inv a) (G.mul a b) := by rw [h, G.mul_one]
    _ = b := by rw [← G.mul_assoc, G.inv_mul, G.one_mul]

def c (G : GroupData) (g x : G.Carrier) := G.mul (G.inv g) (G.mul x g)

lemma comp (g h x : G.Carrier) : c G h (c G g x) = c G (G.mul g h) x := by
  have e := inverse_eq (G := G) (G.mul g h) (G.mul (G.inv h) (G.inv g)) (by
    rw [G.mul_assoc, ← G.mul_assoc h, G.mul_inv, G.one_mul, G.mul_inv])
  simp only [c, e, G.mul_assoc]

lemma unit_c (x : G.Carrier) : c G G.one x = x := by
  rw [c, inverse_eq G.one G.one (G.one_mul _), G.one_mul, G.mul_one]

lemma chain (a : Conjugate G H K) (b : Conjugate G K L) : Conjugate G H L := by
  obtain ⟨g, hg⟩ := a
  obtain ⟨h, hh⟩ := b
  refine ⟨G.mul g h, fun x => ?_⟩
  change H x ↔ L (c G (G.mul g h) x)
  rw [← comp]
  exact (hg x).trans (hh _)

lemma rev (a : Conjugate G H K) : Conjugate G K H := by
  obtain ⟨g, hg⟩ := a
  refine ⟨G.inv g, fun x => ?_⟩
  have t : H (c G (G.inv g) x) ↔ K (c G g (c G (G.inv g) x)) := hg _
  rw [comp, G.inv_mul, unit_c] at t
  exact t.symm

lemma invariant (A : GroupAction G) (E : G.Carrier → Prop) (g : G.Carrier) (p : A.Space) :
    OrbitStratum A E (A.act g p) ↔ OrbitStratum A E p := by
  have a : Conjugate G (Stab A (A.act g p)) (Stab A p) := by
    refine ⟨g, fun x => ?_⟩
    unfold Stab
    rw [A.act_mul, A.act_mul]
    constructor
    · intro h
      rw [h, ← A.act_mul, G.inv_mul, A.act_one]
    · intro h
      have t := congrArg (A.act g) h
      rw [← A.act_mul, G.mul_inv, A.act_one] at t
      exact t
  exact ⟨chain (rev a), chain a⟩

lemma rigid (fin : IsFiniteSub G H) (sub : ∀ x, K x → H x) :
    Conjugate G K H ↔ ∀ x, K x ↔ H x := by
  constructor
  · intro a
    obtain ⟨g, hg⟩ := rev a
    obtain ⟨n, f, r, hr, _⟩ := fin
    let _ : Finite (Subtype H) := Finite.of_injective f (Function.LeftInverse.injective hr)
    have mem (x : Subtype H) : K (c G g x.val) := (hg _).mp x.property
    let u : Subtype H → Subtype H := fun x => ⟨_, sub _ (mem x)⟩
    have inj : Function.Injective u := by
      intro x y e
      have t : c G (G.inv g) (c G g x.val) = c G (G.inv g) (c G g y.val) :=
        congrArg (fun z : Subtype H => c G (G.inv g) z.val) e
      rw [comp, comp, G.mul_inv, unit_c, unit_c] at t
      exact Subtype.ext t
    intro x
    refine ⟨sub x, fun hx => ?_⟩
    obtain ⟨y, hy⟩ := Finite.surjective_of_injective inj ⟨x, hx⟩
    change K (Subtype.val (⟨x, hx⟩ : Subtype H))
    rw [← hy]
    exact mem y
  · intro h
    refine ⟨G.one, fun x => ?_⟩
    change K x ↔ H (c G G.one x)
    rw [unit_c]
    exact h x

end OMA.Aux_mo_485050

open OMA.Aux_mo_485050

theorem OMA.solution : type_of% @OMA.S_mo_485050.main := by
  refine ⟨fun _ => invariant, ?_, ?_, fun _ _ _ => rigid, ?_⟩
  · intro G A E F
    exact ⟨fun h _ => ⟨fun a => chain a h, fun a => chain a (rev h)⟩,
      fun h _ a => h (chain (rev a.1) a.2)⟩
  · intro G A D fin p
    have dim (q : A.Space) : D.orbitDim q = D.dimG := by
      simpa only [D.finite_stab_dim_zero q (fin q), Nat.add_zero] using D.orbit_stabilizer_dim q
    refine ⟨dim p, D.closed_of_minimal_dim p (fun q h => ?_)⟩
    rw [dim q, dim p] at h
    exact Nat.lt_irrefl _ h
  · intro G A E fin p hp S
    have eqv (g : G.Carrier) (s : S.Slice) :
        OrbitStratum A E (A.act g (S.embed s)) ↔ FixedLocus S.rep (S.chart s) := by
      rw [invariant]
      have r := rigid (fin p) (S.stab_subset s)
      constructor
      · intro a h hh
        exact (S.chart_stab s h hh).mp ((r.mp (chain a (rev hp)) h).mpr hh)
      · intro a
        exact chain (r.mpr fun h => ⟨S.stab_subset s h,
          fun hh => (S.chart_stab s h hh).mpr (a h hh)⟩) hp
    refine ⟨⟨FixedLocus S.rep, ?_, eqv⟩, eqv⟩
    refine ⟨S.rep.act_zero, ?_, ?_⟩
    · intro u v hu hv h hh
      rw [S.rep.act_add h hh, hu h hh, hv h hh]
    · intro a v hv h hh
      rw [S.rep.act_smul h hh, hv h hh]
