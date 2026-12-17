import OMAStatements.S_mo_260531
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

open OMA.S_mo_260531

namespace OMA.P_mo_260531

variable {C : CStarHomotopyCat} {S : CompactStabilization C} {H A B : C.Obj}

theorem ad_id (S : CompactStabilization C) (v : S.isom.Carrier) :
    C.Homotopy (S.ad v) (C.id S.K) := by
  have h := S.ad_homotopy_of_orth _ _
    (S.isom.orth_mul_right _ _ v S.isom.w1_orth_w2)
  rw [S.ad_mul] at h
  have h₂ := C.homotopy_trans (C.homotopy_symm
    (S.ad_homotopy_of_orth _ _ S.isom.w1_orth_w2)) S.ad_w1_homotopy_id
  have h₃ := C.homotopy_comp (C.homotopy_refl (S.ad v)) h₂
  rw [C.comp_id] at h₃
  exact C.homotopy_trans (C.homotopy_symm h₃)
    (C.homotopy_trans (C.homotopy_symm h) S.ad_w1_homotopy_id)

def right (p : C.Hom C.unit H) (X : C.Obj) :=
  C.comp (C.runitInv X) (C.tensorMap (C.id X) p)

def left (p : C.Hom C.unit H) (X : C.Obj) :=
  C.comp (C.lunitInv X) (C.tensorMap p (C.id X))

theorem right_nat (p : C.Hom C.unit H) (f : C.Hom A B) :
    C.comp f (right p B) = C.comp (right p A) (C.tensorMap f (C.id H)) := by
  have h := congrArg (fun g => C.comp (C.runitInv A) (C.comp g (C.runitInv B)))
    (C.runit_nat f)
  simp only [← C.comp_assoc, C.inv_runit, C.id_comp] at h
  simp only [C.comp_assoc, C.runit_inv, C.comp_id] at h
  unfold right
  rw [← C.comp_assoc, ← h, C.comp_assoc, C.comp_assoc, ← C.tensorMap_comp,
    ← C.tensorMap_comp, C.comp_id, C.id_comp, C.id_comp, C.comp_id]

theorem right_braid (p : C.Hom C.unit H) (X : C.Obj) :
    C.comp (right p X) (C.braid X H) = left p X := by
  have h : C.comp (C.runitInv X) (C.braid X C.unit) = C.lunitInv X := by
    rw [← C.comp_id (C.comp (C.runitInv X) (C.braid X C.unit)), ← C.lunit_inv X,
      C.comp_assoc, ← C.comp_assoc (C.braid X C.unit), C.lunit_braid,
      ← C.comp_assoc, C.inv_runit, C.id_comp]
  unfold right left
  rw [C.comp_assoc, C.braid_nat, ← C.comp_assoc, h]

theorem left_braid (p : C.Hom C.unit H) (X : C.Obj) :
    C.comp (left p X) (C.braid H X) = right p X := by
  rw [← right_braid, C.comp_assoc, C.braid_inv, C.comp_id]

theorem swap_beta (p : C.Hom C.unit H) (f : C.Hom A B) :
    (∃ b : C.Hom B (C.tensor A H),
      C.Homotopy (C.comp f b) (right p A) ∧
      C.Homotopy (C.comp b (C.tensorMap f (C.id H))) (right p B)) ↔
    (∃ b : C.Hom B (C.tensor H A),
      C.Homotopy (C.comp f b) (left p A) ∧
      C.Homotopy (C.comp b (C.tensorMap (C.id H) f)) (left p B)) := by
  constructor
  · rintro ⟨b, h, k⟩
    refine ⟨C.comp b (C.braid A H), ?_, ?_⟩
    · simpa only [C.comp_assoc, right_braid] using
        C.homotopy_comp h (C.homotopy_refl (C.braid A H))
    · simpa only [C.comp_assoc, C.braid_nat, right_braid] using
        C.homotopy_comp k (C.homotopy_refl (C.braid B H))
  · rintro ⟨b, h, k⟩
    refine ⟨C.comp b (C.braid H A), ?_, ?_⟩
    · simpa only [C.comp_assoc, left_braid] using
        C.homotopy_comp h (C.homotopy_refl (C.braid H A))
    · simpa only [C.comp_assoc, C.braid_nat, left_braid] using
        C.homotopy_comp k (C.homotopy_refl (C.braid H B))

def extend (E : CornerEmbeddingData C S H) (b : C.Hom A (C.tensor B H)) :=
  C.comp (C.tensorMap b (C.id S.K))
    (C.comp (C.assoc B H S.K) (C.tensorMap (C.id B) E.theta))

theorem extend_pre (E : CornerEmbeddingData C S H) (f : C.Hom A B)
    {X : C.Obj} (b : C.Hom B (C.tensor X H)) :
    C.comp (C.tensorMap f (C.id S.K)) (extend E b) = extend E (C.comp f b) := by
  simp only [extend, ← C.comp_assoc, ← C.tensorMap_comp, C.comp_id]

theorem extend_post (E : CornerEmbeddingData C S H) (f : C.Hom A B)
    {X : C.Obj} (b : C.Hom X (C.tensor A H)) :
    C.comp (extend E b) (C.tensorMap f (C.id S.K)) =
      extend E (C.comp b (C.tensorMap f (C.id H))) := by
  have h : C.comp (C.tensorMap (C.id A) E.theta) (C.tensorMap f (C.id S.K)) =
      C.comp (C.tensorMap f (C.tensorMap (C.id H) (C.id S.K)))
        (C.tensorMap (C.id B) E.theta) := by
    simp only [C.tensorMap_id, ← C.tensorMap_comp, C.id_comp, C.comp_id]
  simp only [extend, C.tensorMap_comp, C.comp_id, C.comp_assoc, C.assoc_nat, h]
  rw [← C.comp_assoc (C.assoc A H S.K), ← C.assoc_nat]
  simp only [← C.comp_assoc, ← C.tensorMap_comp, C.comp_id]

theorem unit_assoc (X K : C.Obj) :
    C.comp (C.tensorMap (C.runitInv X) (C.id K)) (C.assoc X C.unit K) =
      C.tensorMap (C.id X) (C.lunitInv K) := by
  have h := congrArg (fun g => C.comp (C.tensorMap (C.runitInv X) (C.id K))
    (C.comp g (C.tensorMap (C.id X) (C.lunitInv K)))) (C.triangle X K)
  simpa only [C.comp_assoc (C.assoc X C.unit K), ← C.tensorMap_comp,
    C.lunit_inv, C.comp_id, C.tensorMap_id, C.inv_runit, C.id_comp] using h

theorem extend_corner (E : CornerEmbeddingData C S H) (X : C.Obj) :
    extend E (right E.phi X) = C.tensorMap (C.id X) (S.ad E.cornerIsom) := by
  unfold extend right
  have h := C.tensorMap_comp (C.runitInv X) (C.tensorMap (C.id X) E.phi)
    (C.id S.K) (C.id S.K)
  rw [C.comp_id] at h
  rw [h, C.comp_assoc, ← C.comp_assoc
    (C.tensorMap (C.tensorMap (C.id X) E.phi) (C.id S.K)), C.assoc_nat]
  simp only [← C.comp_assoc, unit_assoc, ← C.tensorMap_comp, C.id_comp]
  rw [C.comp_assoc, E.corner_eq_ad]

theorem extend_h (E : CornerEmbeddingData C S H)
    {b c : C.Hom A (C.tensor B H)} (h : C.Homotopy b c) :
    C.Homotopy (extend E b) (extend E c) :=
  C.homotopy_comp (C.tensorMap_homotopy h (C.homotopy_refl _)) (C.homotopy_refl _)

theorem sufficient (E : CornerEmbeddingData C S H) (f : C.Hom A B)
    (h : ∃ b : C.Hom B (C.tensor A H),
      C.Homotopy (C.comp f b) (right E.phi A) ∧
      C.Homotopy (C.comp b (C.tensorMap f (C.id H))) (right E.phi B)) :
    IsStableHomotopyEquiv C S.K f := by
  obtain ⟨b, h, k⟩ := h
  have hc (X : C.Obj) : C.Homotopy (extend E (right E.phi X)) (C.id (C.tensor X S.K)) := by
    rw [extend_corner, ← C.tensorMap_id]
    exact C.tensorMap_homotopy (C.homotopy_refl _) (ad_id S _)
  exact ⟨extend E b, by rw [extend_pre]; exact C.homotopy_trans (extend_h E h) (hc A),
    by rw [extend_post]; exact C.homotopy_trans (extend_h E k) (hc B)⟩

theorem necessary (p : C.Hom C.unit S.K) (f : C.Hom A B)
    (h : IsStableHomotopyEquiv C S.K f) :
    ∃ b : C.Hom B (C.tensor A S.K),
      C.Homotopy (C.comp f b) (right p A) ∧
      C.Homotopy (C.comp b (C.tensorMap f (C.id S.K))) (right p B) := by
  obtain ⟨g, h, k⟩ := h
  refine ⟨C.comp (right p B) g, ?_, ?_⟩
  · rw [← C.comp_assoc, right_nat, C.comp_assoc]
    simpa only [C.comp_id] using C.homotopy_comp (C.homotopy_refl (right p A)) h
  · rw [C.comp_assoc]
    simpa only [C.comp_id] using C.homotopy_comp (C.homotopy_refl (right p B)) k

def model : CStarHomotopyCat where
  Obj := Unit
  Hom _ _ := Bool
  id _ := true
  comp := Bool.and
  id_comp := by intros; rfl
  comp_id := by intros; simp
  comp_assoc := by intros; exact Bool.and_assoc _ _ _
  Homotopy := Eq
  homotopy_refl := by intros; rfl
  homotopy_symm := by intros; exact Eq.symm ‹_›
  homotopy_trans := by intros; exact Eq.trans ‹_› ‹_›
  homotopy_comp := by intros; congr 1
  tensor _ _ := ()
  unit := ()
  tensorMap := Bool.and
  tensorMap_id := by intros; rfl
  tensorMap_comp := by intros; ac_rfl
  tensorMap_homotopy := by intros; congr 1
  assoc _ _ _ := true
  assoc_nat := by intros; simp [Bool.and_assoc]
  lunit _ := true
  lunitInv _ := true
  lunit_inv := by intros; rfl
  inv_lunit := by intros; rfl
  lunit_nat := by intros; simp
  runit _ := true
  runitInv _ := true
  runit_inv := by intros; rfl
  inv_runit := by intros; rfl
  runit_nat := by intros; simp
  triangle := by intros; rfl
  braid _ _ := true
  braid_inv := by intros; rfl
  braid_nat := by intros; simp [Bool.and_comm]
  lunit_braid := by intros; rfl

def stab : CompactStabilization model where
  K := ()
  isom := ⟨Unit, (), fun _ _ => (), fun _ _ => True, fun _ _ _ _ => trivial, (), (), trivial⟩
  ad _ := true
  ad_one := rfl
  ad_mul _ _ := rfl
  ad_homotopy_of_orth _ _ _ := rfl
  ad_w1_homotopy_id := rfl

theorem concrete (d : Nat) (hd : 1 ≤ d) : Nonempty (TypeBij (Fin d × Nat) Nat) := by
  refine ⟨⟨fun x => x.1.val + d * x.2, fun n => (⟨n % d, Nat.mod_lt _ hd⟩, n / d), ?_, ?_⟩⟩
  · rintro ⟨⟨r, hr⟩, q⟩
    simp [Nat.add_mul_mod_self_left, Nat.add_mul_div_left, Nat.mod_eq_of_lt hr,
      Nat.div_eq_of_lt hr]
    rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr, Nat.zero_add]
  · intro n
    exact Nat.mod_add_div n d

end OMA.P_mo_260531

open OMA.P_mo_260531

theorem OMA.solution : type_of% @OMA.S_mo_260531.main := by
  refine ⟨fun _ S v => ad_id S v, ?_, ?_, ?_, ?_⟩
  · intro C S H E A B f h
    exact sufficient E f h
  · intro C S H E A B f h
    exact sufficient E f ((swap_beta E.phi f).mpr h)
  · intro C S E A B f
    have h := Iff.intro (necessary E.phi f) (sufficient E f)
    exact ⟨h, h.trans (swap_beta E.phi f)⟩
  · refine ⟨⟨model, stab, ⟨⟨true, true, true, rfl, rfl, (), rfl⟩⟩,
        (), (), true, false, by change ¬ (true = false); decide⟩, ?_, concrete, ?_⟩
    · exact ⟨⟨fun n => 2 * n, by intros; omega⟩,
        ⟨fun n => 2 * n + 1, by intros; omega⟩, by
          intro m n
          change 2 * m ≠ 2 * n + 1
          omega⟩
    · exact ⟨⟨Nat.pairEquiv, Nat.pairEquiv.symm, Nat.pairEquiv.left_inv,
        Nat.pairEquiv.right_inv⟩⟩
