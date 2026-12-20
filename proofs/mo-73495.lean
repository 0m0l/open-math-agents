import OMAStatements.S_mo_73495
import Mathlib

-- Problem: mo-73495
-- Upstream: https://mathoverflow.net/questions/73495
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_73495
namespace OMA.Aux_mo_73495

theorem colim {P : DirPoset} {A B C : DirSys P}
    (f : DirSysHom A B) (g : DirSysHom B C)
    (e : ∀ i, let _ := C.inst i
              ∀ y, g.hom i y = 0 ↔ ∃ x, f.hom i x = y) :
    IsDirColimExactAt f g := by
  let _ := C.inst
  let van : (Σ i, C.G i) → Prop := fun p => ∃ k, ∃ h : P.le p.1 k, C.map h p.2 = 0
  have move : ∀ p q, DirEquiv C p q → van p → van q := by
    rintro p q ⟨k, a, b, eq⟩ ⟨l, c, z⟩
    obtain ⟨m, u, v⟩ := P.directed k l
    refine ⟨m, P.le_trans b u, ?_⟩
    rw [← C.map_trans b u, ← eq, C.map_trans]
    exact (C.map_trans c v p.2).symm.trans
      ((congrArg (C.map v) z).trans (C.map_zero v))
  let V : DirColim C → Prop := Quot.lift van (by
    rintro p q ⟨k, a, b, eq⟩
    exact propext ⟨move p q ⟨k,a,b,eq⟩, move q p ⟨k,b,a,eq.symm⟩⟩)
  intro y
  constructor
  · refine Quot.inductionOn y ?_
    rintro ⟨i,b⟩ h
    have hv : V (dirColimMap g (Quot.mk (DirEquiv B) ⟨i,b⟩)) := by
      rw [h]
      exact ⟨_, P.le_refl P.base, C.map_zero _⟩
    change ∃ k, ∃ a : P.le i k, C.map a (g.hom i b) = 0 at hv
    obtain ⟨k,a,z⟩ := hv
    rw [g.comm] at z
    obtain ⟨x,hx⟩ := (e k _).mp z
    refine ⟨Quot.mk (DirEquiv A) ⟨k,x⟩, Quot.sound ?_⟩
    exact ⟨k, P.le_refl k, a, (B.map_refl k _).trans hx⟩
  · rintro ⟨x,rfl⟩
    refine Quot.inductionOn x ?_
    rintro ⟨i,x⟩
    obtain ⟨k,a,b⟩ := P.directed i P.base
    apply Quot.sound
    refine ⟨k,a,b,?_⟩
    change C.map a (g.hom i (f.hom i x)) = C.map b 0
    rw [(e i _).mpr ⟨x,rfl⟩, C.map_zero, C.map_zero]

theorem liftSeq (A B C : NatInvSys) (f : NatInvHom A B) (g : NatInvHom B C)
    (e : ∀ n y, let _ := C.inst n; g.hom n y = 0 ↔ ∃ x, f.hom n x = y)
    (s : ∀ n z, ∃ y, g.hom n y = z) (t : ∀ n a, ∃ a', A.t n a' = a)
    (z : InvLim C) : ∃ y : InvLim B, invLimMap g y = z := by
  let _ := B.inst
  let _ := C.inst
  let F := fun n => {y : B.G n // g.hom n y = z.val n}
  have step (n) (y : F n) : ∃ w : F (n+1), B.t n w.val = y.val := by
    obtain ⟨b,hb⟩ := s (n+1) (z.val (n+1))
    have h : g.hom n (y.val - B.t n b) = 0 := by
      apply add_right_cancel (b := g.hom n (B.t n b))
      rw [← g.hom_add, sub_add_cancel, y.property, zero_add, ← g.comm, hb, z.property]
    obtain ⟨a,ha⟩ := (e n _).mp h
    obtain ⟨u,hu⟩ := t n a
    refine ⟨⟨f.hom (n+1) u + b, ?_⟩, ?_⟩
    · rw [g.hom_add, (e _ _).mpr ⟨u,rfl⟩, zero_add, hb]
    · rw [B.t_add, f.comm, hu, ha, sub_add_cancel]
  obtain ⟨b,hb⟩ := s 0 (z.val 0)
  let w : ∀ n, F n := Nat.rec (motive := F) ⟨b,hb⟩ (fun n y => (step n y).choose)
  exact ⟨⟨fun n => (w n).val, fun n => (step n (w n)).choose_spec⟩,
    Subtype.ext (funext fun n => (w n).property)⟩

theorem valMod (n : ℕ) (b : ℤ) :
    ((modTwoPow n b).val : ℤ) = b % (2^n : ℤ) := by
  simp only [modTwoPow, Nat.cast_pow, Nat.cast_ofNat]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem proj (n : ℕ) (b : ℤ) :
    projTwoPow n (modTwoPow (n+1) b) = modTwoPow n b := by
  apply Fin.ext
  apply (Nat.cast_injective (R := ℤ))
  simp only [projTwoPow, Int.natCast_emod, valMod, Nat.cast_pow, Nat.cast_ofNat]
  exact Int.emod_emod_of_dvd _ (pow_dvd_pow _ (by omega))

def rep : ℕ → ℤ
  | 0 => 0
  | n+1 => 4 * rep n + 1

theorem divRep (n : ℕ) : (2:ℤ)^n ∣ 3 * rep n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨2*k, ?_⟩
    rw [rep, pow_succ]
    linear_combination 4 * hk

end OMA.Aux_mo_73495
open OMA.Aux_mo_73495

theorem OMA.solution : type_of% @OMA.S_mo_73495.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B C D E F G _ _ _ _ _ _ _ i p d j q r u v uv vu h a b c e l
    refine ⟨?_, a,b,c,e,?_⟩
    · intro y
      constructor
      · intro hy
        obtain ⟨x,hx⟩ := (h (v.toFun y)).mp (by rwa [uv])
        exact ⟨x, (congrArg u.toFun hx).trans (uv y)⟩
      · rintro ⟨x,rfl⟩
        exact (h _).mpr ⟨x,rfl⟩
    · intro y
      change u.toFun (r.toFun y) = 0 ↔ _
      rw [← l y]
      constructor
      · intro hy
        simpa only [vu, v.map_zero] using congrArg v.toFun hy
      · intro hy
        rw [hy, u.map_zero]
  · intro P A B C D E F i p d j q r h
    exact ⟨colim r i (fun k => (h k).1), colim i p (fun k => (h k).2.1),
      colim p d (fun k => (h k).2.2.1), colim d j (fun k => (h k).2.2.2.1),
      colim j q (fun k => (h k).2.2.2.2.1), colim q r (fun k => (h k).2.2.2.2.2)⟩
  · intro A B C f g inj e
    refine ⟨?_, ?_, liftSeq A B C f g e⟩
    · intro x y h
      exact Subtype.ext (funext fun n => inj n _ _ (congrFun (congrArg Subtype.val h) n))
    · intro y
      constructor
      · intro h
        have ex (n) := (e n (y.val n)).mp (congrFun (congrArg Subtype.val h) n)
        choose x hx using ex
        refine ⟨⟨x, ?_⟩, Subtype.ext (funext hx)⟩
        intro n
        apply inj n
        rw [← f.comm, hx, hx, y.property]
      · rintro ⟨x,rfl⟩
        exact Subtype.ext (funext fun n => (e n _).mpr ⟨x.val n,rfl⟩)
  · have powEq (n : ℕ) : twoPowInt n = (2:ℤ)^n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [twoPowInt, ih, pow_succ, mul_comm]
    refine ⟨?_, ?_, ?_, ?_, proj, ?_⟩
    · intro n a b h
      rw [powEq] at h
      exact mul_left_cancel₀ (by positivity) h
    · intro n b
      rw [powEq]
      constructor
      · intro h
        obtain ⟨a,ha⟩ := Int.dvd_of_emod_eq_zero (show b % (2:ℤ)^n = 0 by
          rw [← valMod, h]; rfl)
        exact ⟨a,ha.symm⟩
      · rintro ⟨a,ha⟩
        have h := valMod n b
        rw [Int.emod_eq_zero_of_dvd ⟨a,ha.symm⟩] at h
        omega
    · intro n c
      refine ⟨c.val, Fin.ext ((Nat.cast_injective (R := ℤ)) ?_)⟩
      rw [valMod, Int.emod_eq_of_lt (by omega) (by exact_mod_cast c.isLt)]
    · intro n a
      rw [twoPowInt]
      ring
    · refine ⟨fun n => modTwoPow n (rep n), ?_, ?_⟩
      · intro n
        rw [proj]
        apply Fin.ext
        apply (Nat.cast_injective (R := ℤ))
        rw [valMod, valMod]
        suffices rep n ≡ rep (n+1) [ZMOD (2:ℤ)^n] from this.symm
        rw [Int.modEq_iff_dvd, rep, show 4 * rep n + 1 - rep n = 3 * rep n + 1 by ring]
        exact divRep n
      · rintro ⟨b,hb⟩
        have hd (n : ℕ) : (2:ℤ)^n ∣ 3*b+1 := by
          have hm : rep n ≡ b [ZMOD (2:ℤ)^n] := by
            change rep n % _ = b % _
            rw [← valMod, ← valMod, hb]
          rw [show 3*b+1 = 3*rep n+1 + 3*(b-rep n) by ring]
          exact dvd_add (divRep n) (dvd_mul_of_dvd_right hm.dvd 3)
        have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hd (3*b+1).natAbs)
          (by simpa using (Nat.lt_two_pow_self (n := (3*b+1).natAbs)))
        omega
