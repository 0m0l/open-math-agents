import OMAStatements.S_mo_454344
import Mathlib.LinearAlgebra.Prod

open OMA.S_mo_454344

theorem OMA.solution : type_of% @OMA.S_mo_454344.main := by
  intro R I X _ _ _ _ _ f
  let q := (LinearMap.range f).mkQ
  let F : X × X →ₗ[R] X × (X ⧸ LinearMap.range f) :=
    (LinearMap.fst R X X + LinearMap.snd R X X).prod (q.comp (LinearMap.snd R X X))
  have hF (x y : X) : F (x, y) = (x + y, q y) := rfl
  have hq (y : X) : q y = 0 ↔ y ∈ LinearMap.range f :=
    Submodule.Quotient.mk_eq_zero _
  have hk : pushoutRel R I X f = LinearMap.ker F := by
    ext ⟨x, y⟩
    change (x, y) ∈ LinearMap.range (f.prod (-f)) ↔ (x, y) ∈ LinearMap.ker F
    rw [LinearMap.mem_ker, hF]
    constructor
    · rintro ⟨a, ha⟩
      change (f a, -f a) = (x, y) at ha
      have hx : f a = x := congrArg Prod.fst ha
      have hy : -f a = y := congrArg Prod.snd ha
      rw [← hx, ← hy]
      have haQ : q (f a) = 0 := (hq _).2 ⟨a, rfl⟩
      simp [haQ]
    · intro h
      have hs : x + y = 0 := congrArg Prod.fst h
      have hy : q y = 0 := congrArg Prod.snd h
      obtain ⟨a, ha⟩ := (hq _).1 hy
      refine ⟨-a, ?_⟩
      have hx : x = -y := by
        calc
          x = (x + y) - y := by simp
          _ = -y := by simp [hs]
      change (f (-a), -f (-a)) = (x, y)
      simp [ha, hx]
  let L := (pushoutRel R I X f).liftQ F hk.le
  have hL (p : X × X) : L ((pushoutRel R I X f).mkQ p) = F p := rfl
  have hinj : Function.Injective L :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ F hk)
  have hsurj : Function.Surjective L := by
    rintro ⟨x, z⟩
    obtain ⟨y, rfl⟩ := (LinearMap.range f).mkQ_surjective z
    refine ⟨(pushoutRel R I X f).mkQ (x - y, y), ?_⟩
    rw [hL, hF, sub_add_cancel]
  exact ⟨LinearEquiv.ofBijective L ⟨hinj, hsurj⟩, fun x y => hF x y⟩
