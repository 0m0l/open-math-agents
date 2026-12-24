import OMAStatements.S_mo_259352
import Mathlib

-- Problem: mo-259352
-- Upstream: https://mathoverflow.net/questions/259352
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_259352
open OMA.S_mo_259352
variable {n : ℕ}

lemma sums (f : Fin n → ℤ) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

lemma closed (s : RationalCone n) :
    IsSubmonoid n (InDualMonoid n s) ∧ IsSaturated n (InDualMonoid n s) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v _
    simp [pairing, sums]
  · intro a b ha hb v hv
    simpa [pairing, sums, add_mul, Finset.sum_add_distrib] using add_nonneg (ha v hv) (hb v hv)
  · intro d m hd h v hv
    have e := h v hv
    simp only [pairing, sums, mul_assoc, ← Finset.mul_sum] at e
    exact nonneg_of_mul_nonneg_right (by simpa only [pairing, sums] using e)
      (show (0 : ℤ) < d by omega)

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

lemma mm (A B : Sq n) : matMul A B = (A * B : Sq n) := by
  funext i j
  simp [matMul, sums, Matrix.mul_apply]

lemma mv (A : Sq n) (v : LatticeVec n) : matVec A v = A.mulVec v := by
  funext i
  simp [matVec, sums, Matrix.mulVec, dotProduct]

lemma mi : idMat n = (1 : Sq n) := by
  funext i j
  simp [idMat, Matrix.one_apply]

def mk (A B : Sq n) (h : A * B = 1) (k : B * A = 1) : GLnZ n :=
  ⟨A, B, by rw [mm, h, mi], by rw [mm, k, mi]⟩

def M (a : GLnZ n) : Sq n := Matrix.of a.mat
def reverse (a : GLnZ n) : GLnZ n := ⟨a.inv, a.mat, a.inv_mul, a.mul_inv⟩

lemma cancel (a : GLnZ n) : M a * M (reverse a) = 1 := by
  have h : matMul (M a) (M (reverse a)) = idMat n := a.mul_inv
  rw [mm, mi] at h
  exact h

def tr (a : GLnZ n) : GLnZ n :=
  mk (M a).transpose (M (reverse a)).transpose
    (by rw [← Matrix.transpose_mul, show M (reverse a) * M a = 1 from cancel (reverse a),
            Matrix.transpose_one])
    (by rw [← Matrix.transpose_mul, cancel, Matrix.transpose_one])

lemma dual (a : GLnZ n) (s : RationalCone n) (m : LatticeVec n) :
    InDualMonoid n (mapCone a s) m ↔ InDualMonoid n s (matVec (tr a).mat m) := by
  change (∀ v ∈ s.rays.map (matVec (M a)), 0 ≤ pairing n m v) ↔
    InDualMonoid n s (matVec (M a).transpose m)
  simp only [List.forall_mem_map, InDualMonoid, mv, Matrix.mulVec_transpose]
  have p (x y : LatticeVec n) : pairing n x y = dotProduct x y := sums _
  simp only [p, Matrix.dotProduct_mulVec]

lemma iso (n : ℕ) (F G : Fan n) : ToricIsoData n F G ↔ FanEquivGL n F G := by
  constructor
  · rintro ⟨a, h, k⟩
    refine ⟨tr a, ?_, ?_⟩
    · intro s hs
      obtain ⟨t, ht, e⟩ := h s hs
      exact ⟨t, ht, fun m => (dual (tr a) s m).trans (e m).symm⟩
    · intro t ht
      obtain ⟨s, hs, e⟩ := k t ht
      exact ⟨s, hs, fun m => (dual (tr a) s m).trans (e m).symm⟩
  · rintro ⟨a, h, k⟩
    refine ⟨tr a, ?_, ?_⟩
    · intro s hs
      obtain ⟨t, ht, e⟩ := h s hs
      exact ⟨t, ht, fun m => (e m).symm.trans (dual a s m)⟩
    · intro t ht
      obtain ⟨s, hs, e⟩ := k t ht
      exact ⟨s, hs, fun m => (e m).symm.trans (dual a s m)⟩

lemma reflFan (F : Fan n) : FanEquivGL n F F := by
  apply (iso ..).mp
  have e (s : RationalCone n) (m : LatticeVec n) :
      InDualMonoid n s m ↔ InDualMonoid n s (matVec (1 : Sq n) m) := by
    rw [mv, Matrix.one_mulVec]
  exact ⟨mk 1 1 (one_mul _) (one_mul _), fun s h => ⟨s,h,e s⟩, fun s h => ⟨s,h,e s⟩⟩

lemma symFan (F G : Fan n) (h : FanEquivGL n F G) : FanEquivGL n G F := by
  obtain ⟨a, f, g⟩ := (iso ..).mpr h
  apply (iso ..).mp
  have back (s t : RationalCone n)
      (e : ∀ m, InDualMonoid n t m ↔ InDualMonoid n s (matVec (M a) m))
      (m : LatticeVec n) :
      InDualMonoid n s m ↔ InDualMonoid n t (matVec (M (reverse a)) m) := by
    rw [e, mv, mv, Matrix.mulVec_mulVec, cancel, Matrix.one_mulVec]
  refine ⟨reverse a, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, e⟩ := g t ht
    exact ⟨s, hs, back s t e⟩
  · intro s hs
    obtain ⟨t, ht, e⟩ := f s hs
    exact ⟨t, ht, back s t e⟩

lemma transFan (F G H : Fan n) (h : FanEquivGL n F G) (k : FanEquivGL n G H) :
    FanEquivGL n F H := by
  obtain ⟨a, f, g⟩ := (iso ..).mpr h
  obtain ⟨b, p, q⟩ := (iso ..).mpr k
  apply (iso ..).mp
  have prod (x y : GLnZ n) :
      M x * M y * (M (reverse y) * M (reverse x)) = 1 := by
    rw [← mul_assoc, mul_assoc (M x), cancel, mul_one, cancel]
  have comp (m : LatticeVec n) :
      matVec (M a * M b) m = matVec a.mat (matVec b.mat m) := by
    change _ = matVec (M a) (matVec (M b) m)
    rw [mv, mv, mv, Matrix.mulVec_mulVec]
  refine ⟨mk _ _ (prod a b) (prod (reverse b) (reverse a)), ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, e⟩ := f s hs
    obtain ⟨u, hu, d⟩ := p t ht
    exact ⟨u, hu, fun m => (d m).trans ((e _).trans (iff_of_eq (congrArg _ (comp m).symm)))⟩
  · intro u hu
    obtain ⟨t, ht, d⟩ := q u hu
    obtain ⟨s, hs, e⟩ := g t ht
    exact ⟨s, hs, fun m => (d m).trans ((e _).trans (iff_of_eq (congrArg _ (comp m).symm)))⟩

def shear : GLnZ 2 where
  mat := shearMat2
  inv := fun i j => if i = j then 1 else if i.val = 0 then -1 else 0
  mul_inv := by funext i j; fin_cases i <;> fin_cases j <;> decide
  inv_mul := by funext i j; fin_cases i <;> fin_cases j <;> decide

lemma sheared : FanEquivGL 2 fanP2 fanP2Sheared := by
  change FanEquivGL 2 fanP2 (fanP2.map (mapCone shear))
  refine ⟨shear, fun s hs => ⟨_, List.mem_map_of_mem hs, fun _ => Iff.rfl⟩, ?_⟩
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact ⟨s, hs, fun _ => Iff.rfl⟩

def testRay (s : RationalCone 2) (m : LatticeVec 2) : Bool :=
  s.rays.all fun v => decide (0 ≤ pairing 2 m v)

def signPair (s : RationalCone 2) := (testRay s (vec2 1 0), testRay s (vec2 0 1))

lemma distinct : ¬ FanEquivGL 2 fanP2 fanP1xP1 := by
  rintro ⟨a, _, h⟩
  have nd : (fanP1xP1.map signPair).Nodup := by decide
  have sub : fanP1xP1.map signPair ⊆ fanP2.map (signPair ∘ mapCone a) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨s, hs, e⟩ := h t ht
    have eq (m : LatticeVec 2) : testRay (mapCone a s) m = testRay t m := by
      apply Bool.eq_iff_iff.mpr
      simpa [testRay, InDualMonoid] using e m
    exact List.mem_map.mpr ⟨s, hs, by simp only [Function.comp_apply, signPair, eq]⟩
  have le := nd.length_le_of_subset sub
  simp [fanP2, fanP1xP1] at le

end OMA.Aux_mo_259352

open OMA.S_mo_259352 OMA.Aux_mo_259352

theorem OMA.solution : type_of% @OMA.S_mo_259352.main := by
  have bad : ¬ IsSaturated 1 cuspidalMonoid := by
    intro h
    have e := h 2 (fun _ => 1) (by decide) (by unfold cuspidalMonoid; norm_num)
    norm_num [cuspidalMonoid] at e
  refine ⟨fun _ s => closed s, ⟨?_, ?_, bad, ?_⟩, iso,
    fun _ => ⟨reflFan, symFan, transFan⟩, ⟨sheared, (iso ..).mpr sheared⟩,
    distinct, fun h => distinct ((iso ..).mp h)⟩
  · constructor
    · exact Or.inl rfl
    · unfold cuspidalMonoid
      intro u v hu hv
      dsimp only
      omega
  · exact ⟨fun _ => 3, fun _ => 2, Or.inr (by decide), Or.inr (by decide), rfl⟩
  · intro s e
    apply bad
    intro d m hd hm
    exact (e m).mpr ((closed s).2 d m hd ((e _).mp hm))
