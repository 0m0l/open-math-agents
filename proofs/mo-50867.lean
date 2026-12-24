import OMAStatements.S_mo_50867
import Mathlib.Tactic
import Mathlib.Algebra.Ring.MinimalAxioms

namespace OMA.S_mo_50867

private abbrev commRingOf {R : Type} (radd rmul : R → R → R)
    (rneg : R → R) (rzero rone : R)
    (h : IsCommRing R radd rmul rneg rzero rone) : CommRing R :=
  letI : Add R := ⟨radd⟩
  letI : Mul R := ⟨rmul⟩
  letI : Neg R := ⟨rneg⟩
  letI : Zero R := ⟨rzero⟩
  letI : One R := ⟨rone⟩
  CommRing.ofMinimalAxioms h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

private theorem lastDegree {V : Type} (z : V) (x : Nat → V)
    (h0 : x 0 ≠ z) (N : Nat) (hN : ∀ k, N < k → x k = z) :
    ∃ d, x d ≠ z ∧ ∀ k, d < k → x k = z := by
  induction N with
  | zero => exact ⟨0, h0, hN⟩
  | succ N ih =>
    by_cases h : x (N + 1) = z
    · apply ih
      intro k hk
      by_cases he : k = N + 1
      · simpa only [he] using h
      · exact hN k (by omega)
    · exact ⟨N + 1, h, hN⟩

private theorem polyLeftOne (f : Nat → Int) (n k : Nat) :
    polyMulAux polyOne f n k = f n := by
  induction k with
  | zero => simp [polyMulAux, polyOne]
  | succ k ih => simp [polyMulAux, polyOne, ih]

private theorem polyRightOne (f : Nat → Int) (n k : Nat) (hk : k ≤ n) :
    polyMulAux f polyOne n k = if k < n then 0 else f n := by
  induction k with
  | zero => cases n <;> simp [polyMulAux, polyOne]
  | succ k ih =>
    rw [polyMulAux, ih (by omega), if_pos (by omega)]
    by_cases h : k + 1 < n
    · have he : n - (k + 1) = (n - (k + 1) - 1) + 1 := by omega
      rw [if_pos h, he]
      simp [polyOne]
    · have he : k + 1 = n := by omega
      simp [he, polyOne]

private theorem polyRightZero (f : Nat → Int) (n k : Nat) :
    polyMulAux f polyZero n k = 0 := by
  induction k with
  | zero => simp [polyMulAux, polyZero]
  | succ k ih => simp [polyMulAux, polyZero, ih]

private theorem detCoordinates {R : Type} (neg : R → R) (z e q : R) (i : Fin 10) :
    det2Vec neg z e q i = if i = 3 then e else if i = 5 then neg q else z := by
  fin_cases i <;> rfl

private theorem dimSum (n : Nat) :
    6 * peterWeylDimSum n = (n + 3) * (n + 2) * (n + 1) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
    have ih := dimSum n
    simp only [peterWeylDimSum]
    calc
      _ = 6 * ((n + 3) * (n + 3)) + 6 * peterWeylDimSum n := by ring
      _ = _ := by rw [ih]; ring

end OMA.S_mo_50867

open OMA.S_mo_50867

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_50867.main := by
  refine ⟨?_, ?_, ?_, ?_, dimSum⟩
  · intro R V radd rmul rneg rzero rone q vz va vn sm gm gone c0
      hID _ _ hq hG A B C D hAs hBs hCs hDs hAB hAC hBD hCD hdet
    classical
    let : CommRing R := commRingOf radd rmul rneg rzero rone hID.1
    have h10 : (1 : R) ≠ 0 := hID.2.1
    have hdom : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0 := hID.2.2
    change q ≠ (1 : R) at hq
    rcases hG with ⟨hz, hn, ha, hsadd, hsmul, _, hsneg, htors, hcOne, hOne,
      hcZero, hcMul, hcSmul, hcAdd, hcNeg, hlowL, hlowR, hzeroR, _, htop⟩
    change ∀ r v, sm r v = vz → r = (0 : R) ∨ v = vz at htors
    change ∀ r s v, sm (r + s) v = va (sm r v) (sm s v) at hsadd
    change ∀ r s v, sm (r * s) v = sm r (sm s v) at hsmul
    change ∀ r v, sm (-r) v = vn (sm r v) at hsneg
    have hcancel : ∀ a b c, va a b = va a c → b = c := by
      intro a b c h
      simpa only [← ha, hn, hz] using congrArg (va (vn a)) h
    have haz : ∀ v, va v vz = v := by
      intro v
      apply hcancel (vn v)
      rw [← ha, hn, hz]
    have hnz : vn vz = vz := by simpa only [haz] using hn vz
    have hsz : ∀ r, sm r vz = vz := by
      intro r
      let x : Nat → V := fun m => sm r (gone m)
      have hx : c0 x = r := by
        dsimp [x]
        rw [hcSmul, hcOne]
        exact mul_one r
      have hh := hzeroR x (fun _ => vz) (fun _ => rfl) 0
      rw [hlowL x (fun _ => vz) 0 (fun _ _ => rfl), hx] at hh
      exact hh
    have kill : ∀ (X Y : Nat → V), c0 X ≠ 0 →
        (∀ m, gm X Y m = sm q (gm Y X m) ∨ gm Y X m = sm q (gm X Y m)) →
        ∀ m, Y m = vz := by
      intro X Y hx hxy m
      by_contra hy
      have he : ∃ k, Y k ≠ vz := ⟨m, hy⟩
      let d := Nat.find he
      have hd : Y d ≠ vz := Nat.find_spec he
      have hmin : ∀ k, k < d → Y k = vz := by
        intro k hk
        by_contra h
        exact Nat.find_min he hk h
      have hL := hlowL X Y d hmin
      have hR := hlowR X Y d hmin
      have hs : sm (c0 X) (Y d) = sm (q * c0 X) (Y d) := by
        rcases hxy d with hh | hh <;> simpa only [hL, hR, hsmul] using hh
      have heq : sm (-(q * c0 X) + c0 X) (Y d) = vz := by
        rw [hsadd, hsneg, ← hs, hn]
      rcases htors _ _ heq with heq | hh
      · have hh : (1 - q) * c0 X = 0 := by linear_combination heq
        rcases hdom _ _ hh with h | h
        · exact hq (sub_eq_zero.mp h).symm
        · exact hx h
      · exact hd hh
    have scalar : ∀ (X Y : Nat → V),
        HasFiniteSupport vz X → HasFiniteSupport vz Y →
        c0 X ≠ 0 → c0 Y ≠ 0 →
        (∀ m, 1 ≤ m → gm X Y m = vz) →
        ∀ m, 1 ≤ m → X m = vz ∧ Y m = vz := by
      intro X Y ⟨nx, hnx⟩ ⟨ny, hny⟩ hx hy hxy
      obtain ⟨dx, hdx, hdx'⟩ := lastDegree vz X
        (fun h => hx ((hcZero X).2 h)) nx hnx
      obtain ⟨dy, hdy, hdy'⟩ := lastDegree vz Y
        (fun h => hy ((hcZero Y).2 h)) ny hny
      have hsum : dx + dy = 0 := by
        by_contra h
        exact htop X Y dx dy hdx hdx' hdy hdy' (hxy _ (by omega))
      intro m hm
      exact ⟨hdx' m (by omega), hdy' m (by omega)⟩
    have hc : c0 A * c0 D + -(q * (c0 B * c0 C)) = 1 := by
      have hh := congrArg c0 (funext hdet)
      rw [hcAdd, hcNeg, hcSmul, hcMul, hcMul, hcOne] at hh
      exact hh
    by_cases had : c0 A * c0 D = 0
    · have hbc : -(q * (c0 B * c0 C)) = 1 := by simpa only [had, zero_add] using hc
      have hq0 : q ≠ 0 := fun h => h10 (by simpa [h] using hbc.symm)
      have hb : c0 B ≠ 0 := fun h => h10 (by simpa [h] using hbc.symm)
      have hc' : c0 C ≠ 0 := fun h => h10 (by simpa [h] using hbc.symm)
      have hA := kill B A hb (fun m => Or.inr (hAB m))
      have hD := kill B D hb (fun m => Or.inl (hBD m))
      have hpos : ∀ m, 1 ≤ m → gm B C m = vz := by
        intro m hm
        have hh := hdet m
        rw [hzeroR A D hD m, hz, hOne m hm] at hh
        have hh' := hn (sm q (gm B C m))
        rw [hh, hz] at hh'
        exact (htors _ _ hh').resolve_left hq0
      have hBC := scalar B C hBs hCs hb hc' hpos
      exact ⟨fun m hm => ⟨hA m, (hBC m hm).1, (hBC m hm).2, hD m⟩,
        Or.inr ⟨hA, hD, hbc⟩⟩
    · have ha' : c0 A ≠ 0 := fun h => had (by simp [h])
      have hd' : c0 D ≠ 0 := fun h => had (by simp [h])
      have hB := kill A B ha' (fun m => Or.inl (hAB m))
      have hC := kill A C ha' (fun m => Or.inl (hAC m))
      have hpos : ∀ m, 1 ≤ m → gm A D m = vz := by
        intro m hm
        have hh := hdet m
        rwa [hzeroR B C hC m, hsz, hnz, haz, hOne m hm] at hh
      have hAD := scalar A D hAs hDs ha' hd' hpos
      have hb : c0 B = (0 : R) := (hcZero B).2 (hB 0)
      have had' : c0 A * c0 D = 1 := by simpa [hb] using hc
      exact ⟨fun m hm => ⟨(hAD m hm).1, hB m, hC m, (hAD m hm).2⟩,
        Or.inl ⟨hB, hC, had'⟩⟩
  · have hr (f : Nat → Int) (m : Nat) : polyMul f polyOne m = f m := by
      simpa [polyMul] using polyRightOne f m m (le_refl m)
    have hl (f : Nat → Int) (m : Nat) : polyMul polyOne f m = f m :=
      polyLeftOne f m m
    refine ⟨?_, ?_, ?_, ?_, ?_, by decide⟩
    · intro m
      simp [hl, hr]
    · intro m
      simp [hl, hr]
    · intro m
      simp [hl, hr]
    · intro m
      simp [hl, hr]
    · intro m
      simp [polyMul, polyLeftOne, polyRightZero]
  · refine ⟨?_, ?_, ?_⟩
    · rintro m ⟨i, j, k, l⟩ h
      change i = 0 ∨ l = 0 at h
      have hmin : min (i + m) (l + m) = m := by rcases h with h | h <;> omega
      simp [pbwSplit, pbwCombine, hmin]
    · rintro ⟨i, j, k, l⟩
      simp only [pbwSplit, pbwCombine, Prod.mk.injEq, true_and]
      omega
    · intro R radd rmul rneg rzero rone q qi h
      exact h
  · intro R radd rmul rneg rzero rone q qi hR hqi
    let : CommRing R := commRingOf radd rmul rneg rzero rone hR
    have ha (x y : R) : radd x y = x + y := rfl
    have hm (x y : R) : rmul x y = x * y := rfl
    have hn (x : R) : rneg x = -x := rfl
    have hz : rzero = (0 : R) := rfl
    have ho : rone = (1 : R) := rfl
    change q * qi = 1 at hqi
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [delta2, detCoordinates, rsub, ha, hm, hn, hz, ho] <;>
        first | ring1 | linear_combination -hqi
    · simp [eps2, detCoordinates, ha, hz, ho]
    · intro v hv
      change v 3 + -(q * v 5) = 0 at hv
      constructor
      · intro j
        fin_cases j <;>
          simp [harmonicFunctional, delta2, rsub, ha, hm, hn, hz] <;>
          first
          | ring1
          | exact hv
          | linear_combination -(v 2) * hqi
          | linear_combination -(v 6) * hqi
          | linear_combination -q * hv - (v 5) * hqi
      · intro i
        fin_cases i <;>
          simp [harmonicFunctional, delta2, rsub, ha, hm, hn, hz] <;>
          first
          | ring1
          | exact hv
          | linear_combination -(v 1) * hqi
          | linear_combination -(v 8) * hqi
          | linear_combination -q * hv - (v 5) * hqi
    · intro u hu
      change u * (1 + q * q) = 1 at hu
      constructor
      · intro v
        constructor
        · simp [harmonicFunctional, detCoordinates, rsub, ha, hm, hn, hz, ho]
          linear_combination -(v 3 - q * v 5) * hu
        · intro i
          simp [rsub, ha, hm, hn]
      · simp [harmonicFunctional, eps2, rsub, ha, hm, hn, hz, ho]
        exact ⟨by ring1, by linear_combination hu⟩
    · intro hq2 h10 ⟨ψ, hpadd, hpmul, hpdet, hpker⟩
      change 1 + q * q = 0 at hq2
      change (1 : R) ≠ 0 at h10
      change ∀ x y, ψ (fun i => x i + y i) = ψ x + ψ y at hpadd
      change ∀ c x, ψ (fun i => c * x i) = c * ψ x at hpmul
      let d := det2Vec rneg rzero rone q
      let e3 := basis10 rzero rone 3
      let e5 := basis10 rzero rone 5
      let t := ψ e3
      change ψ d = 1 at hpdet
      have hd : d = fun i => e3 i + (-q) * e5 i := by
        funext i
        fin_cases i <;> simp [d, e3, e5, basis10, detCoordinates, hn, hz, ho]
      have hval : t + (-q) * ψ e5 = 1 := by
        rw [hd, hpadd, hpmul] at hpdet
        exact hpdet
      let v : Fin 10 → R := fun i => e3 i + (-t) * d i
      have hv : ψ v = rzero := by
        change ψ (fun i => e3 i + (-t) * d i) = 0
        rw [hpadd, hpmul, hpdet, mul_one]
        exact add_neg_cancel t
      have hk := hpker v hv 5
      have hrow :
          (fun j => delta2 radd rmul rneg rzero rone q qi v 5 j) =
            fun j => e5 j + (t * q) * d j := by
        funext j
        fin_cases j <;>
          simp [delta2, detCoordinates, basis10, v, d, e3, e5, rsub, ha, hm, hn, hz, ho] <;>
          first | ring1 | linear_combination t * hqi
      rw [hrow, hpadd, hpmul, hpdet, mul_one, hz] at hk
      apply h10
      linear_combination -hval - q * hk + t * hq2
