import OMAStatements.S_mo_234018
import Mathlib

open OMA.S_mo_234018

namespace OMA.P_mo_234018

variable {R : Type} {rR : RingData R} {M N : Type}
variable (m : ModData rR M)

theorem az (x : M) : m.add x m.zero = x := by rw [m.add_comm, m.zero_add]
theorem an (x : M) : m.add x (m.neg x) = m.zero := by rw [m.add_comm, m.add_left_neg]
theorem cancel (a b c : M) (h : m.add a b = m.add a c) : b = c := by
  have h' := congrArg (m.add (m.neg a)) h
  simpa only [← m.add_assoc, m.add_left_neg, m.zero_add] using h'
theorem nn (a : M) : m.neg (m.neg a) = a :=
  cancel m (m.neg a) _ _ (by rw [an, m.add_left_neg])
theorem nz : m.neg m.zero = m.zero := by
  have h := m.add_left_neg m.zero
  rwa [az] at h
theorem mz {m' : ModData rR N} (f : ModHom m m') : f.toFun m.zero = m'.zero := by
  apply cancel m' (f.toFun m.zero)
  rw [az, ← f.map_add, m.zero_add]
theorem mn {m' : ModData rR N} (f : ModHom m m') (x : M) :
    f.toFun (m.neg x) = m'.neg (f.toFun x) := by
  apply cancel m' (f.toFun x)
  rw [← f.map_add, an, mz, an]
theorem sz (r : R) : m.smul r m.zero = m.zero := by
  apply cancel m (m.smul r m.zero)
  rw [az, ← m.smul_add, m.zero_add]
theorem zs (x : M) : m.smul rR.zero x = m.zero := by
  apply cancel m (m.smul rR.zero x)
  rw [az, ← m.add_smul, rR.zero_add]
theorem shuffle (a b c d : M) :
    m.add (m.add a b) (m.add c d) = m.add (m.add a c) (m.add b d) := by
  rw [m.add_assoc, m.add_assoc, ← m.add_assoc b c d, m.add_comm b c, m.add_assoc]

theorem nextVal {n : Nat} (i : Fin n) :
    (finNext i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  unfold finNext
  dsimp
  split
  · rename_i h
    rw [h, Nat.mod_self]
  · rename_i h
    rw [Nat.mod_eq_of_lt (by omega)]
theorem nextInj {n : Nat} : Function.Injective (@finNext n) := by
  intro i j h
  have h' := congrArg Fin.val h
  rw [nextVal, nextVal] at h'
  apply Fin.ext
  split at h' <;> split at h' <;> omega
theorem nextSurj {n : Nat} : Function.Surjective (@finNext n) := by
  intro i
  by_cases h : i.val = 0
  · refine ⟨⟨n-1, by omega⟩, Fin.ext ?_⟩
    rw [nextVal]
    simp only [Fin.val_mk]
    split <;> omega
  · refine ⟨⟨i.val-1, by omega⟩, Fin.ext ?_⟩
    rw [nextVal]
    simp only [Fin.val_mk]
    split <;> omega

theorem quasi {n : Nat} {C D : NPeriodicCpx rR n} (e : ChainHomotopyEquiv C D) :
    IsQuasiIso e.toMap := by
  constructor
  · intro i x hx ⟨y, hy⟩
    have h := e.leftHomotopy.homotopy_eq i x
    change (C.mod (finNext i)).add ((e.invMap.f (finNext i)).toFun ((e.toMap.f (finNext i)).toFun x))
      ((C.mod (finNext i)).neg x) = _ at h
    rw [show (C.d (finNext i)).toFun x = _ from hx, mz, az, ← hy, ← e.invMap.comm] at h
    refine ⟨(C.mod i).add ((e.invMap.f i).toFun y) ((C.mod i).neg ((e.leftHomotopy.h i).toFun x)), ?_⟩
    rw [(C.d i).map_add, mn]
    have h2 := congrArg (fun z => (C.mod (finNext i)).add z x) h
    rw [(C.mod (finNext i)).add_assoc, (C.mod (finNext i)).add_left_neg, az] at h2
    rw [h2, (C.mod (finNext i)).add_comm _ x, (C.mod (finNext i)).add_assoc, an, az]
  · intro i z hz
    refine ⟨(e.invMap.f (finNext i)).toFun z, ?_, ?_⟩
    · unfold IsCycle
      rw [e.invMap.comm, show (D.d (finNext i)).toFun z = _ from hz, mz]
    · refine ⟨(e.rightHomotopy.h i).toFun z, ?_⟩
      have h := e.rightHomotopy.homotopy_eq i z
      change _ = (D.mod (finNext i)).add _ ((e.rightHomotopy.h (finNext i)).toFun ((D.d (finNext i)).toFun z)) at h
      rw [show (D.d (finNext i)).toFun z = _ from hz, mz, az] at h
      exact h.symm

theorem shiftAcyc {n : Nat} (C : NPeriodicCpx rR n) :
    IsAcyclic C ↔ IsAcyclic (shiftCpx C) := by
  constructor
  · intro h i x hx
    change C.obj (finNext (finNext i)) at x
    change (C.mod (finNext (finNext (finNext i)))).neg ((C.d (finNext (finNext i))).toFun x) = (C.mod (finNext (finNext (finNext i)))).zero at hx
    have hx' := congrArg (C.mod (finNext (finNext (finNext i)))).neg hx
    rw [nn, nz] at hx'
    obtain ⟨y, hy⟩ := h (finNext i) x hx'
    refine ⟨(C.mod (finNext i)).neg y, ?_⟩
    change (C.mod (finNext (finNext i))).neg ((C.d (finNext i)).toFun ((C.mod (finNext i)).neg y)) = x
    rw [mn, nn, hy]
  · intro h i
    obtain ⟨j, rfl⟩ := nextSurj i
    intro x hx
    obtain ⟨y, hy⟩ := h j x (by
      change (C.mod (finNext (finNext (finNext j)))).neg ((C.d (finNext (finNext j))).toFun x) = (C.mod (finNext (finNext (finNext j)))).zero
      rw [show (C.d (finNext (finNext j))).toFun x = _ from hx, nz])
    change C.obj (finNext j) at y
    change (C.mod (finNext (finNext j))).neg ((C.d (finNext j)).toFun y) = x at hy
    refine ⟨(C.mod (finNext j)).neg y, ?_⟩
    change (C.d (finNext j)).toFun ((C.mod (finNext j)).neg y) = x
    rw [mn]
    exact hy

theorem disk {n : Nat} : Nonempty (ContractingHomotopy (freeDiskCpx rR n)) ∧
    IsAcyclic (freeDiskCpx rR n) := by
  constructor
  · refine ⟨{h := fun _ => {toFun := fun p => (rR.zero,p.1), map_add := ?_, map_smul := ?_}, contract_eq := ?_}⟩
    · intro x y
      exact congrArg₂ Prod.mk (rR.zero_add rR.zero).symm rfl
    · intro r x
      exact congrArg₂ Prod.mk (sz (regMod rR) r).symm rfl
    · rintro i ⟨a,b⟩
      change (a,b) = (rR.add a rR.zero, rR.add rR.zero b)
      rw [rR.add_comm a rR.zero, rR.zero_add, rR.zero_add]
  · rintro i ⟨a,b⟩ h
    change (b,rR.zero) = (rR.zero,rR.zero) at h
    have hb : b = rR.zero := congrArg Prod.fst h
    exact ⟨(rR.zero,a), by change (a,rR.zero) = (a,b); rw [hb]⟩

theorem liftDisk {n : Nat} (E B : NPeriodicCpx rR n) (p : ChainMap E B)
    (u : ChainMap (freeDiskCpx rR n) B) (hp : IsDegreewiseSurj p) :
    ∃ l : ChainMap (freeDiskCpx rR n) E,
      ∀ (i : Fin n) (x : R × R), (p.f i).toFun ((l.f i).toFun x) = (u.f i).toFun x := by
  classical
  choose b hb using fun i => hp i ((u.f i).toFun (rR.zero,rR.one))
  have ex : ∀ j, ∃ a : E.obj j, ∀ i (h : finNext i = j), (h ▸ (E.d i).toFun (b i)) = a := by
    intro j
    obtain ⟨i,rfl⟩ := nextSurj j
    refine ⟨(E.d i).toFun (b i), ?_⟩
    intro k h
    have eq := nextInj h
    subst k
    rfl
  choose a ha using ex
  have ha' i : a (finNext i) = (E.d i).toFun (b i) := (ha (finNext i) i rfl).symm
  have hd i : (E.d i).toFun (a i) = (E.mod (finNext i)).zero := by
    obtain ⟨j,rfl⟩ := nextSurj i
    rw [ha', E.d_sq]
  have hpa i : (p.f i).toFun (a i) = (u.f i).toFun (rR.one,rR.zero) := by
    obtain ⟨j,rfl⟩ := nextSurj i
    rw [ha', ← p.comm, hb]
    exact u.comm j (rR.zero,rR.one)
  let l : ChainMap (freeDiskCpx rR n) E :=
    { f := fun i =>
        { toFun := fun x => (E.mod i).add ((E.mod i).smul x.1 (a i)) ((E.mod i).smul x.2 (b i))
          map_add := by
            intro x y
            dsimp [freeDiskCpx, prodMod, regMod]
            rw [shuffle, (E.mod i).add_smul, (E.mod i).add_smul]
          map_smul := by
            intro r x
            dsimp [freeDiskCpx, prodMod, regMod]
            rw [(E.mod i).smul_add, (E.mod i).mul_smul, (E.mod i).mul_smul] }
      comm := by
        intro i x
        dsimp [freeDiskCpx]
        rw [(E.d i).map_add, (E.d i).map_smul, (E.d i).map_smul, hd, sz, (E.mod _).zero_add, zs, az, ha'] }
  refine ⟨l, ?_⟩
  intro i x
  dsimp [l]
  rw [(p.f i).map_add, (p.f i).map_smul, (p.f i).map_smul, hpa, hb]
  erw [← (u.f i).map_smul, ← (u.f i).map_smul, ← (u.f i).map_add]
  congr 1
  rcases x with ⟨x,y⟩
  change (rR.add (rR.mul x rR.one) (rR.mul y rR.zero), rR.add (rR.mul x rR.zero) (rR.mul y rR.one)) = (x,y)
  have hz (a : R) : rR.mul a rR.zero = rR.zero := sz (regMod rR) a
  rw [rR.mul_one, rR.mul_one, hz, hz, rR.add_comm x rR.zero, rR.zero_add, rR.zero_add]

theorem zfour (n : Nat) (hn : 0 < n) :
    IsAcyclic (z4Cpx n) ∧ ¬ Nonempty (ContractingHomotopy (z4Cpx n)) := by
  constructor
  · intro i x
    have h : ∀ x : Fin 4, z4Ring.mul ⟨2, by decide⟩ x = z4Ring.zero → ∃ y, z4Ring.mul ⟨2, by decide⟩ y = x := by decide
    exact h x
  · rintro ⟨h⟩
    let i : Fin n := ⟨0, hn⟩
    have e := h.contract_eq i z4Ring.one
    have hs := (h.h (finNext i)).map_smul ⟨2, by decide⟩ z4Ring.one
    change (h.h (finNext i)).toFun ⟨2, by decide⟩ =
      z4Ring.mul ⟨2, by decide⟩ ((h.h (finNext i)).toFun z4Ring.one) at hs
    change z4Ring.one = z4Ring.add (z4Ring.mul ⟨2, by decide⟩ ((h.h i).toFun z4Ring.one))
      ((h.h (finNext i)).toFun ⟨2, by decide⟩) at e
    rw [hs] at e
    have bad : ∀ a b : Fin 4, z4Ring.one ≠ z4Ring.add (z4Ring.mul ⟨2, by decide⟩ a) (z4Ring.mul ⟨2, by decide⟩ b) := by decide
    exact bad _ _ e

def idx {n : Nat} (hn : 0 < n) (k : Int) : Fin n :=
  ⟨(k % (n : Int)).toNat, by have := Int.emod_lt_of_pos k (by exact_mod_cast hn : (0 : Int) < n); omega⟩
theorem idxval {n : Nat} (hn : 0 < n) (k : Int) :
    ((idx hn k).val : Int) = k % (n : Int) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
theorem idxnext {n : Nat} (hn : 0 < n) (k : Int) :
    finNext (idx hn k) = idx hn (k+1) := by
  apply Fin.ext
  apply Int.ofNat.inj
  change (((((idx hn k).val + 1) % n) : Nat) : Int) = ((idx hn (k+1)).val : Int)
  rw [Int.natCast_mod, Int.natCast_add, idxval, idxval, Int.natCast_one]
  exact Int.emod_add_emod _ _ _
def td {n : Nat} (C : NPeriodicCpx rR n) (i j : Fin n) (h : finNext i = j) :
    ModHom (C.mod i) (C.mod j) := h ▸ C.d i
theorem td_sq {n : Nat} (C : NPeriodicCpx rR n) (i j k : Fin n)
    (h : finNext i = j) (h' : finNext j = k) (x : C.obj i) :
    (td C j k h').toFun ((td C i j h).toFun x) = (C.mod k).zero := by
  subst j
  subst k
  exact C.d_sq i x
theorem unfoldC {n : Nat} (hn : 0 < n) (C : NPeriodicCpx rR n) :
    ∃ Z : ZPeriodicCpx rR n, ∀ i : Fin n, Z.obj (Int.ofNat i.val) = C.obj i := by
  refine ⟨{ obj := fun k => C.obj (idx hn k)
            mod := fun k => C.mod (idx hn k)
            d := fun k => td C _ _ (idxnext hn k)
            d_sq := fun k x => td_sq C _ _ _ _ _ x
            perObj := ?_ }, ?_⟩
  · intro k
    apply congrArg C.obj
    apply Fin.ext
    apply Int.ofNat.inj
    change ((idx hn (k+n)).val : Int) = ((idx hn k).val : Int)
    rw [idxval, idxval, Int.add_emod_right]
  · intro i
    apply congrArg C.obj
    apply Fin.ext
    apply Int.ofNat.inj
    change ((idx hn (i.val : Int)).val : Int) = (i.val : Int)
    rw [idxval, Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)]

end OMA.P_mo_234018

open OMA.P_mo_234018

theorem OMA.solution : type_of% @OMA.S_mo_234018.main := by
  refine ⟨?_, ?_, ?_, zfour, ?_⟩
  · intro R r n C D e
    exact quasi e
  · intro R r n C
    exact shiftAcyc C
  · intro R r n hn
    exact ⟨disk.1, disk.2, liftDisk⟩
  · intro R r n hn C
    exact unfoldC hn C
