import OMAStatements.S_mo_225703
import Mathlib

-- Problem: mo-225703
-- Upstream: https://mathoverflow.net/questions/225703
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_225703
open OMA.S_mo_225703

variable {m : ℕ}

lemma fs (f : Fin m → ℤ) : finSum f = ∑ i, f i := by
  induction m with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

variable (h : 0 < m)

def idx (h : 0 < m) (k : ℕ) : Fin m := ⟨k % m, Nat.mod_lt _ h⟩

lemma small (i : Fin m) : idx h i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

lemma wrap : idx h m = idx h 0 := by simp [idx]

lemma pn (i : Fin m) : prevIdx h (nextIdx h i) = i := by
  apply Fin.ext
  change ((i.val + 1) % m + m - 1) % m = i.val
  rw [Nat.add_sub_assoc (by omega : 1 ≤ m), Nat.mod_add_mod,
    show i.val + 1 + (m - 1) = i.val + m by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

lemma np (i : Fin m) : nextIdx h (prevIdx h i) = i := by
  apply Fin.ext
  change ((i.val + m - 1) % m + 1) % m = i.val
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

def diff (h : 0 < m) (f : Fin m → ℤ) (i : Fin m) :=
  f (nextIdx h i) - f i

lemma telescope (F : ℕ → ℤ) :
    (∑ i : Fin m, (F (i.val + 1) - F i.val)) = F m - F 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => F (k+1) - F k), Finset.sum_range_sub]

lemma dd (f : Fin m → ℤ) : divDeg (diff h f) = 0 := by
  rw [divDeg, fs]
  convert telescope (m := m) (fun k => f (idx h k)) using 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [small]; rfl
  · rw [wrap, sub_self]

lemma dm (f : Fin m → ℤ) :
    cycleMoment (diff h f) = m * f (idx h 0) - divDeg f := by
  have t := telescope (m := m) (fun k => ((k : ℤ) - 1) * f (idx h k))
  rw [wrap] at t
  rw [cycleMoment, fs, divDeg, fs]
  suffices (∑ i : Fin m, (i.val : ℤ) * diff h f i) + ∑ i, f i =
      (∑ i : Fin m, ((((i.val + 1 : ℕ) : ℤ) - 1) * f (idx h (i.val+1)) -
        ((i.val : ℤ) - 1) * f (idx h i.val))) by
    rw [t] at this
    push_cast at this
    linarith
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [small, diff]
  change _ = _ * f (nextIdx h i) - _
  push_cast
  ring

lemma primitive (f : Fin m → ℤ) (hf : divDeg f = 0) :
    ∃ g, diff h g = f := by
  let P := fun n => ∑ k ∈ Finset.range n, f (idx h k)
  have z : P m = P 0 := by
    unfold P
    rw [← Fin.sum_univ_eq_sum_range (fun k => f (idx h k))]
    simpa [small, divDeg, fs] using hf
  refine ⟨fun i => P i.val, ?_⟩
  funext i
  have e : P (nextIdx h i).val = P (i.val+1) := by
    change P ((i.val+1) % m) = _
    by_cases a : i.val+1 < m
    · rw [Nat.mod_eq_of_lt a]
    · rw [show i.val+1 = m by omega, Nat.mod_self, z]
  change P (nextIdx h i).val - P i.val = _
  rw [e]
  unfold P
  rw [Finset.sum_range_succ, small]
  ring

lemma constant (f : Fin m → ℤ) (hf : ∀ i, diff h f i = 0) :
    ∀ i j, f i = f j := by
  have a (k : ℕ) (hk : k < m) : f (idx h k) = f (idx h 0) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have e := sub_eq_zero.mp (hf ⟨k, by omega⟩)
      change f (idx h (k+1)) = f ⟨k, _⟩ at e
      rw [e, ← ih (by omega)]
      exact congrArg f (small h ⟨k, by omega⟩).symm
  intro i j
  simpa only [small] using (a i.val i.isLt).trans (a j.val j.isLt).symm

def slope (h : 0 < m) (f : Fin m → ℤ) (i : Fin m) :=
  f (prevIdx h i) - f i

lemma lap (f : Fin m → ℤ) : cycleLaplacian h f = diff h (slope h f) := by
  funext i
  simp only [cycleLaplacian, diff, slope, pn]
  ring

lemma ds (f : Fin m → ℤ) : divDeg (slope h f) = 0 := by
  have e : slope h f = diff h (fun i => -f (prevIdx h i)) := by
    funext i
    simp [diff, slope, pn]; ring
  rw [e, dd]

lemma kernel (f : Fin m → ℤ) :
    (∀ i, cycleLaplacian h f i = 0) ↔ ∀ i j, f i = f j := by
  constructor
  · rw [lap]
    intro a
    have c := constant h _ a
    have z := ds h f
    rw [divDeg, fs] at z
    have b (i : Fin m) : slope h f i = 0 := by
      have e : (∑ j, slope h f j) = ∑ _ : Fin m, slope h f i :=
        Finset.sum_congr rfl fun j _ => c j i
      rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at z
      exact (mul_eq_zero.mp z).resolve_left (by positivity)
    apply constant h
    intro i
    have e := b (nextIdx h i)
    rw [slope, pn] at e
    unfold diff
    omega
  · intro c i
    rw [cycleLaplacian, c (prevIdx h i) i, c (nextIdx h i) i]
    ring

lemma imageLap (D : Fin m → ℤ) :
    (∃ f, D = cycleLaplacian h f) ↔
      divDeg D = 0 ∧ ∃ q : ℤ, cycleMoment D = m * q := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [lap, dd, dm, ds, sub_zero]
    exact ⟨rfl, _, rfl⟩
  · rintro ⟨d,q,e⟩
    obtain ⟨g,rfl⟩ := primitive h D d
    rw [dm] at e
    let C := g (idx h 0) - q
    have z : divDeg (fun i => g i - C) = 0 := by
      rw [divDeg, fs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← fs]
      change divDeg g - _ = _
      unfold C
      linarith
    obtain ⟨p,hp⟩ := primitive h _ z
    refine ⟨fun i => -p (nextIdx h i), ?_⟩
    rw [lap]
    have b : slope h (fun i => -p (nextIdx h i)) = diff h p := by
      funext i
      simp [slope, diff, np]; ring
    rw [b, hp]
    funext i
    simp [diff]

lemma dsub (D E : Fin m → ℤ) :
    divDeg (fun i => D i - E i) = divDeg D - divDeg E := by
  simp [divDeg, fs, Finset.sum_sub_distrib]

lemma msub (D E : Fin m → ℤ) :
    cycleMoment (fun i => D i - E i) = cycleMoment D - cycleMoment E := by
  simp [cycleMoment, fs, mul_sub, Finset.sum_sub_distrib]

lemma classify (D E : Fin m → ℤ) :
    CycleLinEq h D E ↔ divDeg D = divDeg E ∧
      ∃ q : ℤ, cycleMoment E - cycleMoment D = m * q := by
  have a := imageLap h (fun i => E i - D i)
  rw [dsub, msub, sub_eq_zero, eq_comm (a := divDeg E)] at a
  rw [← a]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f, funext fun i => by have := hf i; omega⟩
  · rintro ⟨f,hf⟩
    exact ⟨f, fun i => by rw [← hf]; dsimp; omega⟩

lemma nonneg {D : Fin m → ℤ} (a : IsEffective D) : 0 ≤ divDeg D := by
  rw [divDeg, fs]
  exact Finset.sum_nonneg fun i _ => a i

lemma vanish {D : Fin m → ℤ} (a : IsEffective D) (b : divDeg D = 0) :
    cycleMoment D = 0 := by
  rw [divDeg, fs] at b
  have e := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => a i)).mp b
  simp [cycleMoment, fs, e]

lemma realize (d t : ℤ) (hd : 0 < d) (hm : 0 < m) :
    ∃ E : Fin m → ℤ, IsEffective E ∧ divDeg E = d ∧
      (m : ℤ) ∣ cycleMoment E - t := by
  have p : 0 < (m : ℤ) := by positivity
  have a := Int.emod_nonneg t p.ne'
  let j : Fin m := ⟨(t % m).toNat, (Int.toNat_lt a).mpr (Int.emod_lt_of_pos t p)⟩
  let o : Fin m := ⟨0, hm⟩
  refine ⟨fun i => (if i = o then d-1 else 0) + (if i = j then 1 else 0), ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs <;> omega
  · simp [divDeg, fs, Finset.sum_add_distrib]
  · simp [cycleMoment, fs, mul_add, mul_ite, Finset.sum_add_distrib, o, j, a]
    exact ⟨-(t / m), by linarith [Int.emod_add_mul_ediv t (m : ℤ)]⟩

lemma lower (D : Fin m → ℤ) (k : ℤ) (hk : k < divDeg D) :
    RankAtLeast h D k := by
  intro E _ e
  obtain ⟨B,b,d,t⟩ := realize (divDeg (fun i => D i - E i))
    (cycleMoment (fun i => D i - E i)) (by rw [dsub]; omega) h
  exact ⟨B,b,(classify h _ _).mpr ⟨d.symm,t⟩⟩

lemma minus (D : Fin m → ℤ) : RankAtLeast h D (-1) := by
  intro E a b
  have := nonneg a
  omega

lemma upper (D : Fin m → ℤ) (k : ℤ) (hk : divDeg D < k) (p : 0 < k) :
    ¬ RankAtLeast h D k := by
  intro r
  obtain ⟨E,a,b,_⟩ := realize k 0 p h
  obtain ⟨B,c,e⟩ := r E a b
  have d := ((classify h _ _).mp e).1
  rw [dsub] at d
  have := nonneg c
  omega

lemma zeroTest (D : Fin m → ℤ) (d : divDeg D = 0) :
    RankAtLeast h D 0 ↔ (m : ℤ) ∣ cycleMoment D := by
  have z : divDeg (fun _ : Fin m => (0 : ℤ)) = 0 := by simp [divDeg, fs]
  have w : cycleMoment (fun _ : Fin m => (0 : ℤ)) = 0 := by simp [cycleMoment, fs]
  constructor
  · intro r
    obtain ⟨B,b,e⟩ := r _ (fun _ => le_rfl) z
    obtain ⟨a,q,t⟩ := (classify h _ _).mp e
    rw [dsub,d,z] at a
    rw [msub,w,vanish b (by omega)] at t
    exact ⟨-q, by linarith⟩
  · rintro ⟨q,t⟩ E a b
    refine ⟨_,fun _ => le_rfl,(classify h _ _).mpr ⟨?_, -q, ?_⟩⟩
    · rw [dsub,d,b,z,sub_zero]
    · rw [msub,w,vanish a b,t]; ring

lemma posRank (hm : 3 ≤ m) (D : Fin m → ℤ) (d : 0 < divDeg D) :
    IsExactRank h D (divDeg D - 1) := by
  refine ⟨lower h _ _ (by omega), ?_⟩
  rw [sub_add_cancel]
  intro r
  obtain ⟨E,a,b,t⟩ := realize _ (cycleMoment D + 1) d h
  obtain ⟨B,c,e⟩ := r E a b
  obtain ⟨u,q,v⟩ := (classify h _ _).mp e
  rw [dsub,b] at u
  rw [msub,vanish c (by omega)] at v
  obtain ⟨s,w⟩ := t
  have one : (m : ℤ) ∣ 1 := ⟨q-s, by linarith⟩
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) one
  omega

lemma negRank (D : Fin m → ℤ) (d : divDeg D < 0) : IsExactRank h D (-1) := by
  refine ⟨minus h D, ?_⟩
  intro r
  obtain ⟨B,b,e⟩ := r (fun _ => 0) (fun _ => le_rfl) (by simp [divDeg, fs])
  have u := ((classify h _ _).mp e).1
  rw [dsub, show divDeg (fun _ : Fin m => (0 : ℤ)) = 0 by simp [divDeg, fs], sub_zero] at u
  have := nonneg b
  omega

lemma rr (hm : 3 ≤ m) (D : Fin m → ℤ) :
    ∃ r s, IsExactRank h D r ∧ IsExactRank h (fun i => -D i) s ∧ r-s = divDeg D := by
  let E := fun i => -D i
  have e : divDeg E = -divDeg D := by simp [E, divDeg, fs, Finset.sum_neg_distrib]
  rcases lt_trichotomy (divDeg D) 0 with a|a|a
  · exact ⟨_,_,negRank h D a,posRank h hm E (by omega),by omega⟩
  · have t : RankAtLeast h E 0 ↔ RankAtLeast h D 0 := by
      rw [zeroTest h E (by omega), zeroTest h D a]
      simp [E, cycleMoment, fs, Finset.sum_neg_distrib]
    by_cases b : RankAtLeast h D 0
    · exact ⟨0,0,⟨b,upper h D _ (by omega) (by decide)⟩,
        ⟨t.mpr b,upper h E _ (by omega) (by decide)⟩,by omega⟩
    · exact ⟨-1,-1,⟨minus h D,by simpa using b⟩,
        ⟨minus h E,by simpa using mt t.mp b⟩,by omega⟩
  · exact ⟨_,_,posRank h hm D a,negRank h E (by omega),by omega⟩

variable {V E K : Type} (F : FieldData K)

lemma mz (a : K) : F.mul a F.zero = F.zero := by
  let x := F.mul a F.zero
  have b : F.add x x = x := by
    unfold x
    rw [← F.left_distrib, F.zero_add]
  calc
    _ = F.add F.zero x := (F.zero_add x).symm
    _ = F.add (F.neg x) (F.add x x) := by rw [← F.add_assoc, F.add_left_neg]
    _ = F.zero := by rw [b, F.add_left_neg]

lemma cancel {a b c : K} (ha : a ≠ F.zero) (e : F.mul a b = F.mul a c) : b = c := by
  have t := congrArg (F.mul (F.inv a)) e
  simpa only [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha, F.one_mul] using t

lemma mn {a b : K} (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero :=
  fun e => hb (cancel F ha (e.trans (mz F a).symm))

lemma power {a : K} (ha : a ≠ F.zero) (n : ℕ) : powK F a n ≠ F.zero := by
  induction n with
  | zero => exact F.zero_ne_one.symm
  | succ n ih => exact mn F ha ih

lemma shuffle (a b c d : K) :
    F.mul (F.mul a b) (F.mul c d) = F.mul (F.mul a c) (F.mul b d) := by
  rw [F.mul_assoc, ← F.mul_assoc b, F.mul_comm b c, F.mul_assoc c, F.mul_assoc]

lemma pa (a : K) (r s : ℕ) :
    powK F a (r+s) = F.mul (powK F a r) (powK F a s) := by
  induction r with
  | zero => rw [Nat.zero_add, powK, F.one_mul]
  | succ r ih => rw [Nat.succ_add, powK, ih, powK, F.mul_assoc]

lemma pm (a b : K) (n : ℕ) :
    powK F (F.mul a b) n = F.mul (powK F a n) (powK F b n) := by
  induction n with
  | zero => simp [powK,F.one_mul]
  | succ n ih => simp only [powK, ih]; exact shuffle F _ _ _ _

variable {F} {G : DirGraph V E} {u w : V} {p : E → K} {s t : V → K}

lemma along (hp : ∀ e, p e ≠ F.zero) (a : IsGlobalSection F G p s)
    (b : IsGlobalSection F G p t) (path : EdgePath G u w) :
    s u = t u ↔ s w = t w := by
  induction path with
  | refl => exact Iff.rfl
  | fwd e x y _ ih =>
    subst_vars
    rw [← ih, ← a e, ← b e]
    exact ⟨congrArg _, cancel F (hp e)⟩
  | bwd e x y _ ih =>
    subst_vars
    rw [← ih, ← a e, ← b e]
    exact ⟨cancel F (hp e), congrArg _⟩

lemma scale (a : IsGlobalSection F G p s) (c : K) :
    IsGlobalSection F G p (fun i => F.mul c (s i)) := by
  intro e
  dsimp only
  rw [← F.mul_assoc, F.mul_comm _ c, F.mul_assoc, a e]

lemma normalize (a : IsGlobalSection F G p s) (b : s u ≠ F.zero) (c : K) :
    ∃ t, IsGlobalSection F G p t ∧ t u = c := by
  refine ⟨_, scale a (F.mul c (F.inv (s u))), ?_⟩
  rw [F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv_cancel _ b, F.mul_comm, F.one_mul]

end OMA.Aux_mo_225703

open OMA.S_mo_225703 OMA.Aux_mo_225703

theorem OMA.solution : type_of% @OMA.S_mo_225703.main := by
  constructor
  · intro V E K F test G u conn L
    have nz (n : ℕ) (e : E) : tensorPow L n e ≠ F.zero :=
      power F (L.transport_ne_zero e) n
    have z (n : ℕ) : IsGlobalSection F G (tensorPow L n) (fun _ => F.zero) :=
      fun _ => mz F _
    have inj (n : ℕ) (s t : V → K) (a : IsGlobalSection F G (tensorPow L n) s)
        (b : IsGlobalSection F G (tensorPow L n) t) (e : s u = t u) (v : V) :
        s v = t v := (along (nz n) a b (conn v)).mp e
    refine ⟨inj, ?_, ?_, ?_, ?_⟩
    · intro n s t a b
      rcases test (t u) with e|e
      · refine ⟨F.zero,F.one,Or.inr F.zero_ne_one.symm,fun v => ?_⟩
        have tv : t v = F.zero := inj n _ _ b (z n) e v
        rw [F.mul_comm F.zero, mz, F.zero_add, F.one_mul, tv]
      · let c := F.mul (F.neg (s u)) (F.inv (t u))
        have g : IsGlobalSection F G (tensorPow L n) (fun i => F.add (s i) (F.mul c (t i))) := by
          intro i
          dsimp only
          rw [F.left_distrib, a i]
          exact congrArg (F.add _) (scale b c i)
        refine ⟨F.one,c,Or.inl F.zero_ne_one.symm,fun v => ?_⟩
        rw [F.one_mul]
        apply inj n _ _ g (z n) _ v
        dsimp only [c]
        rw [F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv_cancel _ e,
          F.mul_comm _ F.one, F.one_mul, F.add_comm, F.add_left_neg]
    · intro n
      have iffG : IsGaugeTrivial F G (tensorPow L n) ↔
          ∃ s, IsGlobalSection F G (tensorPow L n) s ∧ s u ≠ F.zero := by
        constructor
        · rintro ⟨s,a,b⟩
          exact ⟨s,b,a u⟩
        · rintro ⟨s,a,b⟩
          exact ⟨s,fun v e => b ((along (nz n) a (z n) (conn v)).mpr e),a⟩
      refine ⟨iffG, ?_, ?_⟩
      · rintro ⟨s,a,b⟩
        exact normalize b (a u)
      · intro ng s a
        have e : s u = F.zero := by
          by_contra b
          exact ng (iffG.mpr ⟨s,a,b⟩)
        exact inj n _ _ a (z n) e
    · intro m n s t a b e
      simp only [tensorPow]
      rw [pa, shuffle]
      exact congrArg₂ F.mul (a e) (b e)
    · rintro ⟨s,a,b⟩ n
      refine ⟨fun i => powK F (s i) n,fun i => power F (a i) n,fun e => ?_⟩
      simp only [tensorPow, ← pm, b e]
  · intro m hm
    let h : 0 < m := by omega
    refine ⟨fun f => ?_,classify h,rr h hm⟩
    exact ⟨((imageLap h _).mp ⟨f,rfl⟩).1,((imageLap h _).mp ⟨f,rfl⟩).2,kernel h f⟩
