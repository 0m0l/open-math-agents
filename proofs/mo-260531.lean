import OMAStatements.S_mo_260531
import Mathlib

-- Problem: mo-260531
-- Upstream: https://mathoverflow.net/questions/260531
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_260531
open OMA.S_mo_260531

variable (C : CStarHomotopyCat) (S : CompactStabilization C)

lemma universal (v : S.isom.Carrier) : C.Homotopy (S.ad v) (C.id S.K) := by
  have h := S.ad_homotopy_of_orth _ _ S.isom.w1_orth_w2
  have h₂ := C.homotopy_trans (C.homotopy_symm h) S.ad_w1_homotopy_id
  have hv := C.homotopy_comp (C.homotopy_refl (S.ad v)) h₂
  rw [C.comp_id, ← S.ad_mul] at hv
  exact C.homotopy_trans (C.homotopy_symm hv)
    (C.homotopy_trans (C.homotopy_symm (S.ad_homotopy_of_orth _ _
      (S.isom.orth_mul_right _ _ v S.isom.w1_orth_w2))) S.ad_w1_homotopy_id)

variable {D : C.Obj} (E : CornerEmbeddingData C S D)

def collapse (X : C.Obj) :=
  C.comp (C.assoc X D S.K) (C.tensorMap (C.id X) E.theta)

def corner (X : C.Obj) :=
  C.comp (C.runitInv X) (C.tensorMap (C.id X) E.phi)

lemma reduceCorner (X : C.Obj) :
    C.Homotopy (C.comp (C.tensorMap (corner C S E X) (C.id S.K))
      (collapse C S E X)) (C.id (C.tensor X S.K)) := by
  have ht : C.comp (C.tensorMap (C.runitInv X) (C.id S.K)) (C.assoc X C.unit S.K) =
      C.tensorMap (C.id X) (C.lunitInv S.K) := by
    have h := C.triangle X S.K
    have hh := congrArg (fun f => C.comp f (C.tensorMap (C.id X) (C.lunitInv S.K))) h
    rw [C.comp_assoc, ← C.tensorMap_comp, C.id_comp, C.lunit_inv, C.tensorMap_id,
      C.comp_id] at hh
    rw [hh, ← C.comp_assoc, ← C.tensorMap_comp, C.inv_runit, C.id_comp, C.tensorMap_id, C.id_comp]
  unfold corner collapse
  rw [← C.id_comp (C.id S.K), C.tensorMap_comp (C.runitInv X), C.comp_assoc,
    ← C.comp_assoc (C.tensorMap (C.tensorMap _ _) _), C.assoc_nat, C.comp_assoc,
    ← C.comp_assoc, ht, ← C.tensorMap_comp (C.id X) (C.id X), C.id_comp,
    ← C.tensorMap_comp, C.id_comp, E.corner_eq_ad]
  simpa only [C.tensorMap_id] using
    C.tensorMap_homotopy (C.homotopy_refl (C.id X)) (universal C S E.cornerIsom)

variable {A B : C.Obj} (f : C.Hom A B)

lemma sufficesRight (b : C.Hom B (C.tensor A D))
    (h : C.Homotopy (C.comp f b) (corner C S E A))
    (k : C.Homotopy (C.comp b (C.tensorMap f (C.id D))) (corner C S E B)) :
    IsStableHomotopyEquiv C S.K f := by
  refine ⟨C.comp (C.tensorMap b (C.id S.K)) (collapse C S E A), ?_, ?_⟩
  · rw [← C.comp_assoc, ← C.tensorMap_comp, C.id_comp]
    exact C.homotopy_trans (C.homotopy_comp (C.tensorMap_homotopy h
      (C.homotopy_refl _)) (C.homotopy_refl _)) (reduceCorner C S E A)
  · have hn : C.comp (collapse C S E A) (C.tensorMap f (C.id S.K)) =
        C.comp (C.tensorMap (C.tensorMap f (C.id D)) (C.id S.K)) (collapse C S E B) := by
      unfold collapse
      rw [C.comp_assoc, ← C.tensorMap_comp, C.id_comp, C.comp_id,
        ← C.comp_assoc (C.tensorMap (C.tensorMap _ _) _), C.assoc_nat, C.comp_assoc,
        ← C.tensorMap_comp, C.comp_id, C.tensorMap_id, C.id_comp]
    rw [C.comp_assoc, hn, ← C.comp_assoc, ← C.tensorMap_comp, C.id_comp]
    exact C.homotopy_trans (C.homotopy_comp (C.tensorMap_homotopy k
      (C.homotopy_refl _)) (C.homotopy_refl _)) (reduceCorner C S E B)

def leftCorner (X : C.Obj) :=
  C.comp (C.lunitInv X) (C.tensorMap E.phi (C.id X))

lemma flipCorner (X : C.Obj) :
    C.comp (corner C S E X) (C.braid X D) = leftCorner C S E X := by
  have h : C.comp (C.runitInv X) (C.braid X C.unit) = C.lunitInv X := by
    calc
      _ = C.comp (C.comp (C.runitInv X) (C.braid X C.unit))
          (C.comp (C.lunit X) (C.lunitInv X)) := by rw [C.lunit_inv, C.comp_id]
      _ = _ := by rw [← C.comp_assoc, C.comp_assoc (C.runitInv X) (C.braid X C.unit), C.lunit_braid, C.inv_runit, C.id_comp]
  unfold corner leftCorner
  rw [C.comp_assoc, C.braid_nat, ← C.comp_assoc, h]

lemma sufficesLeft (b : C.Hom B (C.tensor D A))
    (h : C.Homotopy (C.comp f b) (leftCorner C S E A))
    (k : C.Homotopy (C.comp b (C.tensorMap (C.id D) f)) (leftCorner C S E B)) :
    IsStableHomotopyEquiv C S.K f := by
  apply sufficesRight C S E f (C.comp b (C.braid D A))
  · have t := C.homotopy_comp h (C.homotopy_refl (C.braid D A))
    rwa [← flipCorner, C.comp_assoc, C.comp_assoc, C.braid_inv, C.comp_id] at t
  · have t := C.homotopy_comp k (C.homotopy_refl (C.braid D B))
    rw [← flipCorner, C.comp_assoc, C.braid_nat, C.comp_assoc, C.braid_inv, C.comp_id] at t
    rwa [C.comp_assoc]

lemma necessary (F : CornerEmbeddingData C S S.K) (hf : IsStableHomotopyEquiv C S.K f) :
    ∃ b : C.Hom B (C.tensor A S.K), C.Homotopy (C.comp f b) (corner C S F A) ∧
      C.Homotopy (C.comp b (C.tensorMap f (C.id S.K))) (corner C S F B) := by
  obtain ⟨g, h, k⟩ := hf
  have hn : C.comp f (corner C S F B) =
      C.comp (corner C S F A) (C.tensorMap f (C.id S.K)) := by
    have hu : C.comp f (C.runitInv B) =
        C.comp (C.runitInv A) (C.tensorMap f (C.id C.unit)) := by
      have t := C.runit_nat f
      calc
        _ = C.comp (C.runitInv A) (C.comp (C.comp (C.runit A) f) (C.runitInv B)) := by
          rw [← C.comp_assoc, ← C.comp_assoc, C.inv_runit, C.id_comp]
        _ = _ := by rw [← t, C.comp_assoc, C.runit_inv, C.comp_id]
    unfold corner
    rw [← C.comp_assoc, hu, C.comp_assoc, ← C.tensorMap_comp, C.comp_id, C.id_comp,
      C.comp_assoc, ← C.tensorMap_comp, C.id_comp, C.comp_id]
  refine ⟨C.comp (corner C S F B) g, ?_, ?_⟩
  · rw [← C.comp_assoc, hn, C.comp_assoc]
    simpa only [C.comp_id] using C.homotopy_comp (C.homotopy_refl (corner C S F A)) h
  · rw [C.comp_assoc]
    simpa only [C.comp_id] using C.homotopy_comp (C.homotopy_refl (corner C S F B)) k


def model : CStarHomotopyCat where
  Obj := Unit
  Hom _ _ := ℕ
  id _ := 0
  comp a b := a + b
  id_comp := Nat.zero_add
  comp_id := Nat.add_zero
  comp_assoc := Nat.add_assoc
  Homotopy := Eq
  homotopy_refl := Eq.refl
  homotopy_symm := Eq.symm
  homotopy_trans := Eq.trans
  homotopy_comp := congrArg₂ Nat.add
  tensor _ _ := ()
  unit := ()
  tensorMap a b := a + b
  tensorMap_id _ _ := rfl
  tensorMap_comp := by intros; omega
  tensorMap_homotopy := congrArg₂ Nat.add
  assoc _ _ _ := 0
  assoc_nat := by intros; omega
  lunit _ := 0
  lunitInv _ := 0
  lunit_inv _ := rfl
  inv_lunit _ := rfl
  lunit_nat := by intros; omega
  runit _ := 0
  runitInv _ := 0
  runit_inv _ := rfl
  inv_runit _ := rfl
  runit_nat := by intros; omega
  triangle _ _ := rfl
  braid _ _ := 0
  braid_inv _ _ := rfl
  braid_nat := by intros; omega
  lunit_braid _ := rfl

def stab : CompactStabilization model where
  K := ()
  isom := ⟨Unit, (), fun _ _ => (), fun _ _ => True, fun _ _ _ h => h, (), (), trivial⟩
  ad _ := (0 : ℕ)
  ad_one := rfl
  ad_mul _ _ := rfl
  ad_homotopy_of_orth _ _ _ := rfl
  ad_w1_homotopy_id := rfl

def dataK : CornerEmbeddingData model stab stab.K :=
  ⟨(0 : ℕ), (0 : ℕ), (0 : ℕ), rfl, rfl, (), rfl⟩

lemma bij (T : Type) [Encodable T] [Infinite T] : Nonempty (TypeBij T ℕ) := by
  let := Denumerable.ofEncodableOfInfinite T
  let e := Denumerable.eqv T
  exact ⟨⟨e, e.symm, e.left_inv, e.right_inv⟩⟩

end OMA.Aux_mo_260531

open OMA.Aux_mo_260531

theorem OMA.solution : type_of% @OMA.S_mo_260531.main := by
  refine ⟨universal, ?_, ?_, ?_, ?_, ?_, ?_, bij _⟩
  · rintro C S D E A B f ⟨b,h,k⟩
    exact sufficesRight C S E f b h k
  · rintro C S D E A B f ⟨b,h,k⟩
    exact sufficesLeft C S E f b h k
  · intro C S E A B f
    refine ⟨⟨necessary C S f E, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨b,h,k⟩
      exact sufficesRight C S E f b h k
    · intro hf
      obtain ⟨b,h,k⟩ := necessary C S f E hf
      refine ⟨C.comp b (C.braid A S.K), ?_, ?_⟩
      · have t := C.homotopy_comp h (C.homotopy_refl (C.braid A S.K))
        rw [C.comp_assoc, flipCorner] at t
        exact t
      · have t := C.homotopy_comp k (C.homotopy_refl (C.braid B S.K))
        rw [C.comp_assoc, C.braid_nat, flipCorner] at t
        rw [C.comp_assoc]
        exact t
    · rintro ⟨b,h,k⟩
      exact sufficesLeft C S E f b h k
  · exact ⟨model, stab, ⟨dataK⟩, (), (), (0 : ℕ), (1 : ℕ), Nat.zero_ne_one⟩
  · exact ⟨⟨fun n => 2*n, by intros; omega⟩, ⟨fun n => 2*n+1, by intros; omega⟩,
      by intro m n; change 2*m ≠ 2*n+1; omega⟩
  · intro d hd
    let : NeZero d := ⟨by omega⟩
    exact bij _
