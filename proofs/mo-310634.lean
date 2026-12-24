import OMAStatements.S_mo_310634
import Mathlib

-- Problem: mo-310634
-- Upstream: https://mathoverflow.net/questions/310634
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_310634
open OMA.S_mo_310634

variable {A B C : AbGroup}

lemma mz (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  have e := congrArg (B.add (B.neg (f.toFun A.zero))) h
  rwa [← B.add_assoc, B.add_left_neg, B.zero_add, eq_comm] at e

lemma mn (f : AbHom A B) (k : Nat) (x : A.Carrier) :
    f.toFun (nsmul A k x) = nsmul B k (f.toFun x) := by
  induction k with
  | zero => exact mz f
  | succ k ih => rw [nsmul, f.map_add, ih, nsmul]

lemma reflectZero (f : AbHom A B) (hi : Function.Injective f.toFun)
    (k : Nat) (x : A.Carrier) (h : IsNTorsion B k (f.toFun x)) :
    IsNTorsion A k x := by
  apply hi
  rw [mn, mz]
  exact h

lemma liftT (s : ShortExactSeq A B C) (k : Nat) (hd : IsNDivisible A k)
    (y : C.Carrier) (hy : IsNTorsion C k y) :
    ∃ x, IsNTorsion B k x ∧ s.surj.toFun x = y := by
  obtain ⟨x, rfl⟩ := s.surj_surjective y
  have he : s.surj.toFun (B.neg (nsmul B k x)) = C.zero := by
    have e := s.surj.map_add (B.neg (nsmul B k x)) (nsmul B k x)
    unfold IsNTorsion at hy
    rwa [B.add_left_neg, mz, mn, hy, C.add_zero, eq_comm] at e
  obtain ⟨a, ha⟩ := (s.exact_im_eq_ker _).mp he
  obtain ⟨u, rfl⟩ := hd a
  refine ⟨B.add (s.inj.toFun u) x, ?_, ?_⟩
  · have hadd (m : Nat) (v w : B.Carrier) :
        nsmul B m (B.add v w) = B.add (nsmul B m v) (nsmul B m w) := by
      induction m with
      | zero => exact (B.zero_add _).symm
      | succ m ih =>
        simp only [nsmul, ih, B.add_assoc]
        rw [← B.add_assoc (nsmul B m w), B.add_comm (nsmul B m w), B.add_assoc]
    rw [IsNTorsion, hadd, ← mn, ha, B.add_left_neg]
  · rw [s.surj.map_add, (s.exact_im_eq_ker _).mpr ⟨u, rfl⟩, C.zero_add]

lemma descend (s : ShortExactSeq A B C) (k : Nat) (hd : IsNDivisible A k)
    (h : HasNoNTorsion B k) : HasNoNTorsion C k := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := liftT s k hd y hy
  rw [h x hx, mz]

lemma cyclic (n : Nat) (hn : 1 ≤ n) (x : Fin n) :
    nsmul (zmodAbGroup n hn) n x = (zmodAbGroup n hn).zero := by
  have e (k : Nat) :
      (show Fin n from nsmul (zmodAbGroup n hn) k x).val = k * x.val % n := by
    induction k with
    | zero => simp [nsmul, zmodAbGroup]
    | succ k ih =>
      change ((show Fin n from nsmul (zmodAbGroup n hn) k x).val + x.val) % n = _
      rw [ih, Nat.mod_add_mod, Nat.succ_mul]
  apply Fin.ext
  rw [e]
  exact Nat.mul_mod_right _ _

lemma residue {s : Nat} {d : Fin s → Nat} (hd : ∀ i, 1 ≤ d i)
    (f : Fin s → Int) (i : Fin s) :
    ((ext1ModMap s d hd f i).val : Int) = f i % (d i : Int) := by
  have := hd i
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

lemma power (p a k : Nat) : modPow p a k = a ^ k % p := by
  induction k with
  | zero => simp [modPow]
  | succ k ih => rw [modPow, ih, Nat.mod_mul_mod, pow_succ]

end OMA.Aux_mo_310634

open OMA.S_mo_310634 OMA.Aux_mo_310634 in
theorem OMA.solution : type_of% @OMA.S_mo_310634.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B C s n hd
    refine ⟨?_, liftT s n hd, descend s n hd⟩
    intro x hx hz
    obtain ⟨a, rfl⟩ := (s.exact_im_eq_ker x).mp hz
    exact ⟨a, reflectZero s.inj (fun {_ _} => s.inj_injective _ _) n a hx, rfl⟩
  · intro G A B C s n hn hg hd hk
    apply descend s n hd
    intro x hx
    obtain ⟨f, hf⟩ := hk x hx
    apply hf
    intro g
    obtain ⟨v, rfl⟩ := hg g
    rw [mn]
    exact cyclic n hn _
  · intro b s d hd
    refine ⟨?_, ?_, ?_⟩
    · intro r
      refine ⟨fun i => (r i).val, ?_⟩
      funext i
      apply Fin.ext
      apply Int.ofNat_inj.mp
      rw [residue]
      exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast (r i).isLt)
    · intro f g
      constructor
      · rintro ⟨v, hv⟩
        funext i
        apply Fin.ext
        apply Int.ofNat_inj.mp
        rw [residue, residue]
        exact (Int.modEq_iff_dvd.mpr ⟨_, hv i⟩).symm
      · intro h
        have hdiv (i : Fin s) : (d i : Int) ∣ f i - g i := by
          apply Int.modEq_iff_dvd.mp
          change g i % (d i : Int) = f i % (d i : Int)
          rw [← residue hd g, ← residue hd f, h]
        choose v hv using hdiv
        refine ⟨Fin.append (fun _ : Fin b => 0) v, fun i => ?_⟩
        change f i - g i = (d i : Int) * Fin.append _ v (Fin.natAdd b i)
        rw [Fin.append_right, hv]
    · intro f g i
      apply Int.ofNat_inj.mp
      rw [residue, Int.natCast_emod, Int.natCast_add, residue, residue]
      exact Int.add_emod _ _ _
  · intro b d f g
    exact ⟨fun _ => 0, fun i => Fin.elim0 i⟩
  · intro A B f hi ht n hn x hx
    apply hi
    rw [mz]
    apply ht n hn
    rw [IsNTorsion, ← mn, show nsmul A n x = A.zero from hx, mz]
  · intro p n hp hn hc
    obtain ⟨u, hu, he⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (show n.Coprime p from hc) hp.1
    rw [Nat.mul_comm] at he
    refine ⟨u, hu, he, fun t => ?_⟩
    cases n with
    | zero => omega
    | succ k =>
      have hpow : (modPow p t (k+1) : Int) ≡
          (modPow p t k : Int) * t [ZMOD (p : Int)] := by
        rw [modPow, Int.natCast_emod, Int.natCast_mul]
        exact Int.mod_modEq _ _
      have hf : kummerPolyEval p (k+1) t ≡
          (modPow p t k : Int) * t - 1 [ZMOD (p : Int)] :=
        (Int.mod_modEq _ _).trans (hpow.sub (Int.ModEq.refl _))
      have hd : kummerDerivEval p (k+1) t ≡
          ((k+1 : Nat) : Int) * modPow p t k [ZMOD (p : Int)] :=
        Int.mod_modEq _ _
      have h := ((hd.mul_left (t : Int)).sub
        (hf.mul_left ((k+1 : Nat) : Int))).mul_left (u : Int)
      unfold Int.ModEq at h
      rw [h, show (t : Int) * (((k+1 : Nat) : Int) * modPow p t k) -
        ((k+1 : Nat) : Int) * ((modPow p t k : Int) * t - 1) =
        ((k+1 : Nat) : Int) by ring, ← Int.natCast_mul, ← Int.natCast_emod, he]
      rfl
  · intro p hp
    have : Fact p.Prime := ⟨Nat.prime_def.mpr hp⟩
    constructor
    · intro t
      cases p with
      | zero => rfl
      | succ k => rw [kummerDerivEval, Int.mul_emod_right]
    · intro a
      have h : a ^ p ≡ a [MOD p] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        rw [Nat.cast_pow, ZMod.pow_card]
      rw [power, show a ^ p % p = a % p from h]
  · refine ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨Prod.fst, ?_, ?_⟩, ?_⟩
    · exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    · rintro φ ⟨hz, ho, ha, hm⟩
      have he := hm dualF2Eps dualF2Eps
      change φ dualF2Zero = (φ dualF2Eps && φ dualF2Eps) at he
      rw [hz, Bool.and_self] at he
      have ht := ha dualF2One dualF2Eps
      rw [ho, ← he] at ht
      funext ⟨a,b⟩
      cases a <;> cases b
      · exact hz
      · exact he.symm
      · exact ho
      · exact ht
    · let Z := zmodAbGroup 2 (by decide)
      let s : ShortExactSeq trivialAbGroup Z Z :=
        { inj := ⟨fun _ => Z.zero, fun _ _ => (Z.zero_add _).symm⟩
          surj := ⟨id, fun _ _ => rfl⟩
          inj_injective := fun _ _ _ => rfl
          surj_surjective := fun x => ⟨x, rfl⟩
          exact_im_eq_ker := fun x =>
            ⟨fun h => ⟨trivialAbGroup.zero, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩ }
      refine ⟨s, fun f _ => mz f, fun h => ?_⟩
      exact (by decide : (1 : Fin 2) ≠ 0) (h (1 : Fin 2) rfl)
