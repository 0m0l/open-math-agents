import OMAStatements.S_mo_292827

open OMA.S_mo_292827

namespace OMA.P_mo_292827

theorem ag_add_neg (G : AbGroup) (a : G.carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm]; exact G.add_left_neg a

theorem ag_cancel (G : AbGroup) (a b c : G.carrier) (h : G.add a b = G.add a c) : b = c := by
  have h2 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at h2
  exact h2

theorem hom_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply ag_cancel B (f.toFun A.zero)
  rw [← f.map_add, A.zero_add, B.add_zero]

theorem hom_neg {A B : AbGroup} (f : AbHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ag_cancel B (f.toFun a)
  rw [← f.map_add, ag_add_neg A a, ag_add_neg B (f.toFun a), hom_zero]

theorem ag_key (G : AbGroup) (a b : G.carrier) :
    G.add a (G.neg (G.add a (G.neg b))) = b := by
  apply ag_cancel G (G.add a (G.neg b))
  have h1 : G.add (G.add a (G.neg b)) b = a := by
    rw [G.add_assoc, G.add_left_neg, G.add_zero]
  rw [h1]
  generalize G.add a (G.neg b) = c
  rw [← G.add_assoc, G.add_comm c a, G.add_assoc, ag_add_neg, G.add_zero]

theorem transfer {C D : ChainComplex} (f : ChainMap C D) (g : ChainMap D C)
    (H : ChainHomotopy (chainMapComp f g) (chainMapId D)) (q : Int)
    (hC : HomologyZero C q) : HomologyZero D q := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  intro x hx
  have hdx : (D.d p).toFun x = (D.obj p).zero := hx p rfl
  obtain ⟨y, hy⟩ := hC ((g.f (p + 1)).toFun x) (by
    intro r hr
    obtain rfl : r = p := by omega
    show (C.d r).toFun ((g.f (r + 1)).toFun x) = _
    rw [g.comm, hdx, hom_zero])
  have hH := H.homotopy p x
  change (D.obj (p + 1)).add ((f.f (p + 1)).toFun ((g.f (p + 1)).toFun x))
    ((D.obj (p + 1)).neg x) = _ at hH
  rw [hdx, hom_zero, (D.obj (p + 1)).add_zero] at hH
  refine ⟨(D.obj (p + 1 + 1)).add ((f.f (p + 1 + 1)).toFun y)
    ((D.obj (p + 1 + 1)).neg ((H.h (p + 1)).toFun x)), ?_⟩
  rw [(D.d (p + 1)).map_add, hom_neg, f.comm, hy, ← hH, ag_key]

theorem part1 (C D : ChainComplex) (e : ChainHomotopyEquiv C D) (q : Int) :
    HomologyZero C q ↔ HomologyZero D q :=
  ⟨transfer e.toMap e.invMap e.right_homotopy q,
   transfer e.invMap e.toMap e.left_homotopy q⟩

theorem zero_obj (D : ChainComplex) (q : Int)
    (h : ∀ x : (D.obj q).carrier, x = (D.obj q).zero) : HomologyZero D q := by
  intro x _
  exact ⟨(D.obj (q + 1)).zero, by rw [hom_zero]; exact (h x).symm⟩

theorem bc_eval (q : Int) (hq : q ≥ 0) :
    (blochCoeff q = 1 ∧ q % 2 = 1) ∨ (blochCoeff q = 0 ∧ q % 2 = 0) := by
  have hval : ∀ t : Nat, altSignSum t = if t % 2 = 0 then 1 else 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ u ihu =>
        dsimp only [altSignSum]
        rw [ihu]
        split <;> split <;> omega
  unfold blochCoeff
  rw [if_pos hq, hval]
  split <;> omega

theorem dneg (r : Int) (hr : r < 0) (v : (blochWeight0.obj (r + 1)).carrier) :
    (blochWeight0.d r).toFun v = (blochWeight0.obj r).zero := by
  apply Subtype.ext
  change blochCoeff r * (Subtype.val v) = 0
  unfold blochCoeff
  rw [if_neg (by omega), Int.zero_mul]

theorem bloch_zero (q : Int) (hq : q ≠ 0) : HomologyZero blochWeight0 q := by
  by_cases hneg : q < 0
  · apply zero_obj
    intro x
    obtain ⟨v, hv⟩ := x
    apply Subtype.ext
    change v = 0
    rcases hv with h | h
    · exact absurd h (by omega)
    · exact h
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    intro x hx
    have h1 := congrArg Subtype.val (hx p rfl)
    change blochCoeff p * (Subtype.val x) = 0 at h1
    rcases bc_eval p (by omega) with ⟨hb, hpar⟩ | ⟨hb, hpar⟩
    · rw [hb] at h1
      refine ⟨(⟨0, Or.inr rfl⟩ : {v : Int // p + 1 + 1 ≥ 0 ∨ v = 0}), ?_⟩
      apply Subtype.ext
      change blochCoeff (p + 1) * 0 = Subtype.val x
      rw [Int.mul_zero]; omega
    · rcases bc_eval (p + 1) (by omega) with ⟨hb', _⟩ | ⟨_, hpar'⟩
      · refine ⟨(⟨Subtype.val x, Or.inl (by omega)⟩ : {v : Int // p + 1 + 1 ≥ 0 ∨ v = 0}), ?_⟩
        apply Subtype.ext
        change blochCoeff (p + 1) * Subtype.val x = Subtype.val x
        rw [hb']; omega
      · omega

theorem bloch_nonzero : ¬ HomologyZero blochWeight0 0 := by
  intro h
  let x : {v : Int // (0 : Int) ≥ 0 ∨ v = 0} := ⟨1, Or.inl (Int.le_refl 0)⟩
  obtain ⟨y, hy⟩ := h x (by
    intro r hr
    exact dneg r (by omega) _)
  have h1 := congrArg Subtype.val hy
  change blochCoeff 0 * Subtype.val y = 1 at h1
  rcases bc_eval 0 (Int.le_refl 0) with ⟨_, hpar⟩ | ⟨hb, _⟩
  · omega
  · rw [hb, Int.zero_mul] at h1; omega

theorem w1_zero (G : AbGroup) (q : Int) (hq : q ≠ 1) : HomologyZero (weight1Complex G) q := by
  apply zero_obj
  intro x
  obtain ⟨v, hv⟩ := x
  apply Subtype.ext
  change v = G.zero
  rcases hv with h | h
  · exact absurd h hq
  · exact h

theorem w1_nonzero (G : AbGroup) (g : G.carrier) (hg : g ≠ G.zero) :
    ¬ HomologyZero (weight1Complex G) 1 := by
  intro h
  let x : {v : G.carrier // (1 : Int) = 1 ∨ v = G.zero} := ⟨g, Or.inl rfl⟩
  obtain ⟨y, hy⟩ := h x (by
    intro r hr
    rfl)
  have h1 := congrArg Subtype.val hy
  change G.zero = g at h1
  exact hg h1.symm

end OMA.P_mo_292827

open OMA.P_mo_292827 in
theorem OMA.solution : type_of% @OMA.S_mo_292827.main := by
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro n C_U C_pt e hz i hi
    rw [part1 C_U C_pt e]
    apply zero_obj
    intro x
    exact hz _ (by omega) x
  · intro C_U e
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [part1 C_U blochWeight0 e]
      exact bloch_zero _ (by omega)
    · rw [part1 C_U blochWeight0 e]
      have h0 : (2 : Int) * 0 - 0 = 0 := by omega
      rw [h0]
      exact bloch_nonzero
  · intro G C_U e
    refine ⟨fun i hi => ?_, fun ⟨g, hg⟩ => ?_⟩
    · rw [part1 C_U (weight1Complex G) e]
      exact w1_zero G _ (by omega)
    · rw [part1 C_U (weight1Complex G) e]
      have h1 : (2 : Int) * 1 - 1 = 1 := by omega
      rw [h1]
      exact w1_nonzero G g hg
