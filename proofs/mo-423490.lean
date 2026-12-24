import OMAStatements.S_mo_423490
import Mathlib.Data.Fintype.Card

open OMA.S_mo_423490

namespace OMA.P_mo_423490

def isoRefl (R : FusionRing) : FusionRingIso R R :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩

def isoSymm {R S : FusionRing} (f : FusionRingIso R S) : FusionRingIso S R where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv
  map_unit := by rw [← f.map_unit, f.left_inv]
  map_dual j := by
    have h := f.map_dual (f.invFun j)
    rw [f.right_inv] at h
    rw [← h, f.left_inv]
  map_N i j k := by
    rw [← f.map_N, f.right_inv, f.right_inv, f.right_inv]

def isoTrans {R S T : FusionRing} (f : FusionRingIso R S) (g : FusionRingIso S T) :
    FusionRingIso R T where
  toFun i := g.toFun (f.toFun i)
  invFun k := f.invFun (g.invFun k)
  left_inv i := by rw [g.left_inv, f.left_inv]
  right_inv k := by rw [f.right_inv, g.right_inv]
  map_unit := by rw [f.map_unit, g.map_unit]
  map_dual i := by rw [f.map_dual, g.map_dual]
  map_N i j k := by rw [g.map_N, f.map_N]

theorem comm_of_iso {R S : FusionRing} (f : FusionRingIso R S) (h : IsCommutative S) :
    IsCommutative R := fun i j k => by
  rw [← f.map_N, h, f.map_N]

theorem rank_eq {R S : FusionRing} (h : GrothendieckEquiv R S) : R.rank = S.rank := by
  obtain ⟨f⟩ := h
  have := Fintype.card_congr
    (⟨f.toFun, f.invFun, f.left_inv, f.right_inv⟩ : Fin R.rank ≃ Fin S.rank)
  simpa using this

theorem comm_iff (G : FinGroup) : IsCommutative (groupFusionRing G) ↔ IsAbelian G := by
  constructor
  · intro h a b
    have h1 := h a b (G.mul a b)
    change (if G.mul a b = G.mul a b then 1 else 0) =
      (if G.mul b a = G.mul a b then (1 : Nat) else 0) at h1
    by_contra hne
    rw [if_pos rfl, if_neg (fun e => hne e.symm)] at h1
    exact Nat.one_ne_zero h1
  · intro h i j k
    exact congrArg (fun x : Fin G.order => if x = (show Fin G.order from k) then (1 : Nat) else 0) (h i j)

def dmul (n x y : Nat) : Nat :=
  (if x / n = 0 then (x % n + y % n) % n else (x % n + n - y % n) % n) + n * ((x / n + y / n) % 2)

def dinv (n x : Nat) : Nat :=
  if x / n = 0 then (n - x % n) % n else x

def grpS3 : FinGroup where
  order := 6
  e := 0
  mul x y := ⟨dmul 3 x.val y.val % 6, Nat.mod_lt _ (by decide)⟩
  inv x := ⟨dinv 3 x.val % 6, Nat.mod_lt _ (by decide)⟩
  mul_assoc := by decide +kernel
  e_mul := by decide +kernel
  mul_e := by decide +kernel
  inv_mul := by decide +kernel
  mul_inv := by decide +kernel

def grpD4 : FinGroup where
  order := 8
  e := 0
  mul x y := ⟨dmul 4 x.val y.val % 8, Nat.mod_lt _ (by decide)⟩
  inv x := ⟨dinv 4 x.val % 8, Nat.mod_lt _ (by decide)⟩
  mul_assoc := by decide +kernel
  e_mul := by decide +kernel
  mul_e := by decide +kernel
  inv_mul := by decide +kernel
  mul_inv := by decide +kernel

theorem S3_nonab : ¬ IsAbelian grpS3 := by
  unfold IsAbelian; decide +kernel

theorem D4_nonab : ¬ IsAbelian grpD4 := by
  unfold IsAbelian; decide +kernel

def repN (i j k : Fin 3) : Nat :=
  if i.val = 0 then (if j = k then 1 else 0)
  else if j.val = 0 then (if i = k then 1 else 0)
  else if i.val = 1 ∧ j.val = 1 then (if k.val = 0 then 1 else 0)
  else if i.val = 2 ∧ j.val = 2 then 1
  else (if k.val = 2 then 1 else 0)

def repS3 : FusionRing where
  rank := 3
  unit := 0
  dual i := i
  N := repN
  dual_invol _ := rfl
  dual_unit := rfl
  mul_unit_left := by decide +kernel
  mul_unit_right := by decide +kernel
  assoc := by decide +kernel
  duality_unit := by decide +kernel
  frobenius_left := by decide +kernel
  frobenius_right := by decide +kernel

theorem repS3_comm : IsCommutative repS3 := by
  unfold IsCommutative; decide +kernel

theorem sncat_morita (S : FusionCatSystem) {C D : S.Cat} (h : S.MoritaEquiv C D) :
    IsStronglyNoncommCat S C ↔ IsStronglyNoncommCat S D :=
  ⟨fun hC E hE => hC E (S.morita_trans h hE),
   fun hD E hE => hD E (S.morita_trans (S.morita_symm h) hE)⟩

theorem cat_iff (S : FusionCatSystem) {R₁ R₂ : FusionRing} (f : FusionRingIso R₁ R₂) (C : S.Cat) :
    IsCategorification S C R₁ ↔ IsCategorification S C R₂ :=
  ⟨fun ⟨g⟩ => ⟨isoTrans g f⟩, fun ⟨g⟩ => ⟨isoTrans g (isoSymm f)⟩⟩

theorem sn_iff (S : FusionCatSystem) (R₁ R₂ : FusionRing) (h : GrothendieckEquiv R₁ R₂) :
    IsStronglyNoncommRing S R₁ ↔ IsStronglyNoncommRing S R₂ := by
  obtain ⟨f⟩ := h
  constructor
  · rintro ⟨⟨C, hC⟩, h⟩
    exact ⟨⟨C, (cat_iff S f C).1 hC⟩, fun C hC => h C ((cat_iff S f C).2 hC)⟩
  · rintro ⟨⟨C, hC⟩, h⟩
    exact ⟨⟨C, (cat_iff S f C).2 hC⟩, fun C hC => h C ((cat_iff S f C).1 hC)⟩

theorem sn_noncomm (S : FusionCatSystem) (R : FusionRing) (h : IsStronglyNoncommRing S R) :
    ¬ IsCommutative R := by
  rintro hR
  obtain ⟨⟨C, ⟨f⟩⟩, h2⟩ := h
  exact h2 C ⟨f⟩ C (S.morita_refl C) (comm_of_iso f hR)

theorem one_symm (S : FusionCatSystem) {R₁ R₂ : FusionRing} (h : CatMoritaEquivOne S R₁ R₂) :
    CatMoritaEquivOne S R₂ R₁ := by
  obtain ⟨C₁, C₂, h1, h2, hm⟩ := h
  exact ⟨C₂, C₁, h2, h1, S.morita_symm hm⟩

theorem trans_symm (S : FusionCatSystem) {R₁ R₂ : FusionRing} (h : CatMoritaEquivTrans S R₁ R₂) :
    CatMoritaEquivTrans S R₂ R₁ := by
  induction h with
  | single h => exact .single (one_symm S h)
  | trans _ _ ih1 ih2 => exact .trans ih2 ih1

theorem trans_left (S : FusionCatSystem) {R₁ R₂ : FusionRing} (h : CatMoritaEquivTrans S R₁ R₂) :
    ∃ C : S.Cat, IsCategorification S C R₁ := by
  induction h with
  | single h =>
    obtain ⟨C₁, _, h1, _, _⟩ := h
    exact ⟨C₁, h1⟩
  | trans _ _ ih1 _ => exact ih1

theorem tsn_iff (S : FusionCatSystem) {R₁ R₂ : FusionRing} (h : CatMoritaEquivTrans S R₁ R₂) :
    IsTransStronglyNoncommRing S R₁ ↔ IsTransStronglyNoncommRing S R₂ :=
  ⟨fun ⟨_, h1⟩ => ⟨trans_left S (trans_symm S h), fun R' hR' => h1 R' (.trans h hR')⟩,
   fun ⟨_, h2⟩ => ⟨trans_left S h, fun R' hR' => h2 R' (.trans (trans_symm S h) hR')⟩⟩

theorem tsn_sn (S : FusionCatSystem) (R : FusionRing) (h : IsTransStronglyNoncommRing S R) :
    IsStronglyNoncommRing S R :=
  ⟨h.1, fun C hC D hD hcomm =>
    h.2 (S.grothendieck D) (.single ⟨C, D, hC, ⟨isoRefl _⟩, hD⟩) hcomm⟩

inductive Cat4 where
  | c1 | c2a | c2b | c3

def cls : Cat4 → Bool
  | .c1 => true
  | .c2a => true
  | .c2b => false
  | .c3 => false

def groth4 : Cat4 → FusionRing
  | .c1 => groupFusionRing grpD4
  | .c2a => groupFusionRing grpS3
  | .c2b => groupFusionRing grpS3
  | .c3 => repS3

def sys : FusionCatSystem where
  Cat := Cat4
  grothendieck := groth4
  MoritaEquiv C D := cls C = cls D
  morita_refl _ := rfl
  morita_symm h := h.symm
  morita_trans h1 h2 := h1.trans h2

theorem ncD4 : ¬ IsCommutative (groupFusionRing grpD4) := fun h => D4_nonab ((comm_iff _).1 h)
theorem ncS3 : ¬ IsCommutative (groupFusionRing grpS3) := fun h => S3_nonab ((comm_iff _).1 h)

theorem sn_c1 : IsStronglyNoncommCat sys Cat4.c1 := by
  intro D hD
  change cls Cat4.c1 = cls D at hD
  cases D
  · exact ncD4
  · exact ncS3
  · exact absurd hD (by decide)
  · exact absurd hD (by decide)

theorem sn_c2a : IsStronglyNoncommCat sys Cat4.c2a :=
  (sncat_morita sys (C := Cat4.c1) (D := Cat4.c2a) rfl).1 sn_c1

theorem part5 : ∃ (S : FusionCatSystem) (R₁ R₂ R₃ : FusionRing) (C₂a C₂b : S.Cat),
      ¬ IsCommutative R₁ ∧ ¬ IsCommutative R₂ ∧ IsCommutative R₃ ∧
      IsCategorification S C₂a R₂ ∧ IsStronglyNoncommCat S C₂a ∧
      IsCategorification S C₂b R₂ ∧ ¬ IsStronglyNoncommCat S C₂b ∧
      IsStronglyNoncommRing S R₁ ∧ ¬ IsStronglyNoncommRing S R₂ ∧
      ¬ IsTransStronglyNoncommRing S R₁ ∧
      CatMoritaEquivOne S R₁ R₂ ∧ CatMoritaEquivOne S R₂ R₃ ∧
      ¬ CatMoritaEquivOne S R₁ R₃ := by
  have cat2b : IsCategorification sys Cat4.c2b (groupFusionRing grpS3) := ⟨isoRefl _⟩
  have nsn2b : ¬ IsStronglyNoncommCat sys Cat4.c2b := fun h =>
    h Cat4.c3 (show cls Cat4.c2b = cls Cat4.c3 from rfl) repS3_comm
  have one12 : CatMoritaEquivOne sys (groupFusionRing grpD4) (groupFusionRing grpS3) :=
    ⟨Cat4.c1, Cat4.c2a, ⟨isoRefl _⟩, ⟨isoRefl _⟩, rfl⟩
  have one23 : CatMoritaEquivOne sys (groupFusionRing grpS3) repS3 :=
    ⟨Cat4.c2b, Cat4.c3, ⟨isoRefl _⟩, ⟨isoRefl _⟩, rfl⟩
  refine ⟨sys, groupFusionRing grpD4, groupFusionRing grpS3, repS3, Cat4.c2a, Cat4.c2b,
    ncD4, ncS3, repS3_comm, ⟨isoRefl _⟩, sn_c2a, cat2b, nsn2b, ?_, ?_, ?_, one12, one23, ?_⟩
  · refine ⟨⟨Cat4.c1, ⟨isoRefl _⟩⟩, ?_⟩
    intro C hC
    cases C
    · exact sn_c1
    · exact sn_c2a
    · exact absurd (rank_eq hC) (by decide)
    · exact absurd (rank_eq hC) (by decide)
  · intro h
    exact nsn2b (h.2 Cat4.c2b cat2b)
  · intro h
    exact h.2 repS3 (.trans (.single one12) (.single one23)) repS3_comm
  · rintro ⟨C₁, C₃, h1, h3, hm⟩
    change cls C₁ = cls C₃ at hm
    cases C₁ <;> cases C₃ <;>
      first
      | exact absurd hm (by decide)
      | exact absurd (rank_eq h1) (by decide)
      | exact absurd (rank_eq h3) (by decide)

end OMA.P_mo_423490

open OMA.P_mo_423490 in
theorem OMA.solution : type_of% @OMA.S_mo_423490.main := by
  refine ⟨comm_iff, ⟨grpS3, ncS3⟩, ⟨repS3, rfl, repS3_comm, ⟨2, by decide⟩, by decide +kernel,
    by decide +kernel⟩, fun S C D h => sncat_morita S h, sn_iff, sn_noncomm, ?_, ?_, tsn_sn, ?_,
    part5⟩
  · intro S G Cvec Crep hvec hrep hm hsn
    exact hsn.2 Cvec hvec Crep hm hrep
  · intro S R₁ R₂ h
    exact tsn_iff S h
  · intro S
    constructor
    · intro hinv R
      refine ⟨fun hR => ?_, tsn_sn S R⟩
      refine ⟨hR.1, fun R' hR' => ?_⟩
      have key : ∀ A B, CatMoritaEquivTrans S A B → IsStronglyNoncommRing S A →
          IsStronglyNoncommRing S B := by
        intro A B h
        induction h with
        | single h => exact (hinv _ _ h).1
        | trans _ _ ih1 ih2 => exact fun x => ih2 (ih1 x)
      exact sn_noncomm S R' (key _ _ hR' hR)
    · intro heq R₁ R₂ h
      rw [heq, heq]
      exact tsn_iff S (.single h)
