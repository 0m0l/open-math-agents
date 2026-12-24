import OMAStatements.S_mo_266862

namespace OMA.P_mo_266862

open OMA.S_mo_266862

/-! ### Part 0: Arithmetic and `FGAb` helpers -/

private lemma exists_prime_dvd : ∀ m : Nat, 2 ≤ m → ∃ p, IsPrime p ∧ p ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hp : IsPrime m
    · exact ⟨m, hp, Nat.dvd_refl m⟩
    · unfold IsPrime at hp
      have hnot : ¬ ∀ d, d ∣ m → d = 1 ∨ d = m := fun h => hp ⟨hm, h⟩
      have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro hno
        apply hnot
        intro d hd
        apply Classical.byContradiction
        intro hne
        exact hno ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩
      rcases hex with ⟨d, hd, hd1, hdm⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd
      have hd_lt : d < m := Nat.lt_of_le_of_ne hd_le hdm
      have hd2 : 2 ≤ d := by omega
      rcases ih d hd_lt hd2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hd⟩

private lemma isPrime_not_dvd_one {p : Nat} (hp : IsPrime p) : ¬ (p ∣ 1) := by
  intro h
  have := Nat.le_of_dvd (by omega) h
  have := hp.1
  omega

private lemma isPrime_dvd_prime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hd : p ∣ q) :
    p = q := by
  rcases hq.2 p hd with h1 | h2
  · have := hp.1; omega
  · exact h2

private lemma isPrime_gcd_eq_one {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.gcd p q = 1 := by
  rcases hp.2 (Nat.gcd p q) (Nat.gcd_dvd_left p q) with h1 | h2
  · exact h1
  · exfalso
    have hd : p ∣ q := h2 ▸ Nat.gcd_dvd_right p q
    exact hne (isPrime_dvd_prime hp hq hd)

private lemma isPrime_gcd_eq_self {p m : Nat} (hd : p ∣ m) : Nat.gcd m p = p := by
  have h1 : p ∣ Nat.gcd m p := Nat.dvd_gcd hd (Nat.dvd_refl p)
  have h2 : Nat.gcd m p ∣ p := Nat.gcd_dvd_right m p
  exact Nat.dvd_antisymm h2 h1

private lemma inSupport_iff_not_isZero_zero (A : FGAb) :
    FGAb.IsZero A ↔ ∀ q : SpecZ, ¬ FGAb.inSupport A q := by
  constructor
  · rintro ⟨hr, ht⟩ q hq
    cases q with
    | zero => simp [FGAb.inSupport, hr] at hq
    | prime p hp =>
      simp [FGAb.inSupport, hr] at hq
      rcases hq with ⟨m, hm, hpm⟩
      rw [ht m hm] at hpm
      exact isPrime_not_dvd_one hp hpm
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h SpecZ.zero
      simp [FGAb.inSupport] at h0
      exact h0
    · intro m hm
      have hpos := A.tors_pos m hm
      by_cases hm1 : m = 1
      · exact hm1
      · exfalso
        rcases exists_prime_dvd m (by omega) with ⟨p, hp, hpm⟩
        exact h (SpecZ.prime p hp) (Or.inr ⟨m, hm, hpm⟩)

private lemma inSupport_directSum (A B : FGAb) (q : SpecZ) :
    FGAb.inSupport (FGAb.directSum A B) q ↔ FGAb.inSupport A q ∨ FGAb.inSupport B q := by
  cases q with
  | zero =>
    simp only [FGAb.inSupport, FGAb.directSum]
    omega
  | prime p hp =>
    simp only [FGAb.inSupport, FGAb.directSum, List.mem_append]
    constructor
    · rintro (hr | ⟨m, hmA | hmB, hpm⟩)
      · by_cases hA : 0 < A.rank
        · exact Or.inl (Or.inl hA)
        · exact Or.inr (Or.inl (by omega))
      · exact Or.inl (Or.inr ⟨m, hmA, hpm⟩)
      · exact Or.inr (Or.inr ⟨m, hmB, hpm⟩)
    · rintro ((hA | ⟨m, hmA, hpm⟩) | (hB | ⟨m, hmB, hpm⟩))
      · exact Or.inl (by omega)
      · exact Or.inr ⟨m, Or.inl hmA, hpm⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨m, Or.inr hmB, hpm⟩

private lemma inSupport_tensor (A B : FGAb) (q : SpecZ) :
    FGAb.inSupport (FGAb.tensor A B) q ↔ FGAb.inSupport A q ∧ FGAb.inSupport B q := by
  cases q with
  | zero =>
    simp only [FGAb.inSupport, FGAb.tensor]
    exact ⟨fun h => ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩,
      fun ⟨hA, hB⟩ => Nat.mul_pos hA hB⟩
  | prime p hp =>
    simp only [FGAb.inSupport, FGAb.tensor, List.mem_append, List.mem_flatten, List.mem_replicate,
      List.mem_flatMap, List.mem_map]
    constructor
    · rintro (hr | ⟨m, ((⟨l, ⟨hAr, rfl⟩, hmB⟩ | ⟨l, ⟨hBr, rfl⟩, hmA⟩) | ⟨a, ha, b, hb, rfl⟩), hpm⟩)
      · exact ⟨Or.inl (Nat.pos_of_mul_pos_right hr), Or.inl (Nat.pos_of_mul_pos_left hr)⟩
      · exact ⟨Or.inl (by omega), Or.inr ⟨m, hmB, hpm⟩⟩
      · exact ⟨Or.inr ⟨m, hmA, hpm⟩, Or.inl (by omega)⟩
      · exact ⟨Or.inr ⟨a, ha, Nat.dvd_trans hpm (Nat.gcd_dvd_left a b)⟩,
          Or.inr ⟨b, hb, Nat.dvd_trans hpm (Nat.gcd_dvd_right a b)⟩⟩
    · rintro ⟨hA | ⟨a, ha, hpa⟩, hB | ⟨b, hb, hpb⟩⟩
      · exact Or.inl (Nat.mul_pos hA hB)
      · exact Or.inr ⟨b, Or.inl (Or.inl ⟨B.tors, ⟨by omega, rfl⟩, hb⟩), hpb⟩
      · exact Or.inr ⟨a, Or.inl (Or.inr ⟨A.tors, ⟨by omega, rfl⟩, ha⟩), hpa⟩
      · exact Or.inr ⟨Nat.gcd a b, Or.inr ⟨a, ha, b, hb, rfl⟩, Nat.dvd_gcd hpa hpb⟩

private lemma isZero_directSum {A B : FGAb} (hA : FGAb.IsZero A) (hB : FGAb.IsZero B) :
    FGAb.IsZero (FGAb.directSum A B) := by
  rw [inSupport_iff_not_isZero_zero] at hA hB ⊢
  intro q hq
  rcases (inSupport_directSum A B q).mp hq with h1 | h2
  · exact hA q h1
  · exact hB q h2

private lemma isZero_tensor_left {A B : FGAb} (hA : FGAb.IsZero A) :
    FGAb.IsZero (FGAb.tensor A B) := by
  rw [inSupport_iff_not_isZero_zero] at hA ⊢
  intro q hq
  exact hA q ((inSupport_tensor A B q).mp hq).1

private lemma isZero_tensor_right {A B : FGAb} (hB : FGAb.IsZero B) :
    FGAb.IsZero (FGAb.tensor A B) := by
  rw [inSupport_iff_not_isZero_zero] at hB ⊢
  intro q hq
  exact hB q ((inSupport_tensor A B q).mp hq).2

private lemma fgab_zero_isZero : FGAb.IsZero FGAb.zero :=
  ⟨rfl, fun _ h => nomatch h⟩

private def cyclicFG (m : Nat) (hm : 0 < m) : FGAb :=
  ⟨0, [m], fun k hk => by simp at hk; exact hk ▸ hm⟩

private lemma inSupport_cyclicFG_zero (m : Nat) (hm : 0 < m) :
    ¬ FGAb.inSupport (cyclicFG m hm) SpecZ.zero := by
  simp [FGAb.inSupport, cyclicFG]

private lemma inSupport_cyclicFG_prime (m : Nat) (hm : 0 < m) (p : Nat) (hp : IsPrime p) :
    FGAb.inSupport (cyclicFG m hm) (SpecZ.prime p hp) ↔ p ∣ m := by
  simp [FGAb.inSupport, cyclicFG]

private lemma inSupport_int (q : SpecZ) : FGAb.inSupport FGAb.int q := by
  cases q with
  | zero => simp [FGAb.inSupport, FGAb.int]
  | prime p hp => left; simp [FGAb.int]

/-! ### Part 1: Tensor-Nilpotence and Radical Ideals -/

private lemma iterTensor_conn {n : Nat} (C : TruncSpectrumCat n) (X : C.Obj)
    (hX : C.conn 1 X) : ∀ k : Nat, 1 ≤ k → C.conn k (iterTensor C k X)
  | 0, h => by omega
  | 1, _ => hX
  | k + 2, _ => by
    have ih := iterTensor_conn C X hX (k + 1) (by omega)
    exact C.conn_tensor (k + 1) 1 (iterTensor C (k + 1) X) X ih hX

private lemma part1_nilpotence (n : Nat) (C : TruncSpectrumCat n) (X : C.Obj)
    (hX : C.conn 1 X) : C.IsZero (iterTensor C (n + 1) X) :=
  C.trunc_vanish _ (iterTensor_conn C X hX (n + 1) (by omega))

private lemma part1_radical (n : Nat) (C : TruncSpectrumCat n) (I : C.Obj → Prop)
    (hI : IsThickTensorIdeal C I) (hRad : IsRadical C I) :
    (∀ X, C.conn 1 X → I X) ∧ (∀ X, I X ↔ I (C.EM (C.pi0 X))) := by
  have hconn : ∀ X, C.conn 1 X → I X := fun X hX =>
    hRad X (n + 1) (by omega) (hI.1 _ (part1_nilpotence n C X hX))
  refine ⟨hconn, fun X => ?_⟩
  rcases C.postnikov_zero X with ⟨Y, hY, hcof⟩
  have hIY : I Y := hconn Y hY
  exact ⟨fun hIX => hI.2.2.2.1 Y X _ hcof hIY hIX,
    fun hIEM => hI.2.2.1 Y X _ hcof hIY hIEM⟩

/-! ### Part 2: `AbGrp` Retracts & Exact Sequences for `FGAb` -/

private lemma fgab_int_retract_of_rank_pos (A : FGAb) (hr : 0 < A.rank) :
    AbGrp.IsRetract FGAb.int.toAbGrp A.toAbGrp := by
  refine ⟨
    { toFun := fun x => (fun j => if j.val = 0 then x.1 ⟨0, Nat.zero_lt_one⟩ else 0,
        fun i => ⟨0, A.tors_pos _ (List.getElem_mem i.isLt)⟩)
      map_zero := by
        apply Prod.ext
        · funext j; simp [FGAb.toAbGrp]
        · funext i; rfl
      map_add := fun x y => by
        apply Prod.ext
        · funext j
          simp only [FGAb.toAbGrp]
          split
          · rfl
          · simp
        · funext i
          apply Fin.ext
          simp [FGAb.toAbGrp, cyclicMod] },
    { toFun := fun y => (fun _ => y.1 ⟨0, hr⟩, fun i => Fin.elim0 i)
      map_zero := by
        apply Prod.ext
        · funext j; rfl
        · funext i; exact Fin.elim0 i
      map_add := fun x y => by
        apply Prod.ext
        · funext j; rfl
        · funext i; exact Fin.elim0 i },
    fun a => by
      apply Prod.ext
      · funext j
        have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
        subst hj; simp
      · funext i; exact Fin.elim0 i ⟩

private lemma fgab_cyclic_retract_of_mem_tors (A : FGAb) (m : Nat) (hm : m ∈ A.tors) :
    AbGrp.IsRetract (cyclicFG m (A.tors_pos m hm)).toAbGrp A.toAbGrp := by
  rcases List.getElem_of_mem hm with ⟨idx, hidx, rfl⟩
  let m0 := A.tors[idx]
  have hm0 : 0 < m0 := A.tors_pos m0 (List.getElem_mem hidx)
  refine ⟨
    { toFun := fun x => (fun _ => 0, fun i =>
        if h : i.val = idx then ⟨(x.2 ⟨0, by simp [cyclicFG]⟩).val, by
          have hi : i = ⟨idx, hidx⟩ := Fin.ext h
          subst hi; exact (x.2 ⟨0, by simp [cyclicFG]⟩).isLt⟩
        else ⟨0, A.tors_pos _ (List.getElem_mem i.isLt)⟩)
      map_zero := by
        apply Prod.ext
        · funext j; rfl
        · funext i
          apply Fin.ext
          dsimp only
          split <;> rfl
      map_add := fun x y => by
        apply Prod.ext
        · funext j; simp [FGAb.toAbGrp]
        · funext i
          apply Fin.ext
          by_cases h : i.val = idx
          · subst h; simp [FGAb.toAbGrp, cyclicMod, cyclicFG]
          · simp [FGAb.toAbGrp, cyclicMod, h] },
    { toFun := fun y => (Fin.elim0, fun i =>
        ⟨(y.2 ⟨idx, hidx⟩).val, by
          have hi : i = ⟨0, by simp [cyclicFG]⟩ := Fin.ext (by have := i.isLt; simp [cyclicFG] at this; omega)
          subst hi; exact (y.2 ⟨idx, hidx⟩).isLt⟩)
      map_zero := by
        apply Prod.ext
        · funext j; exact Fin.elim0 j
        · funext i; apply Fin.ext; rfl
      map_add := fun x y => by
        apply Prod.ext
        · funext j; exact Fin.elim0 j
        · funext i
          have hi : i = ⟨0, by simp [cyclicFG]⟩ := Fin.ext (by have := i.isLt; simp [cyclicFG] at this; omega)
          subst hi; apply Fin.ext; simp [FGAb.toAbGrp, cyclicMod, cyclicFG] },
    fun a => by
      apply Prod.ext
      · funext j; exact Fin.elim0 j
      · funext i
        have hi : i = ⟨0, by simp [cyclicFG]⟩ := Fin.ext (by have := i.isLt; simp [cyclicFG] at this; omega)
        subst hi; apply Fin.ext; simp ⟩

private lemma fgab_cyclic_mul_exact (p k : Nat) (hp : 0 < p) (hk : 0 < k) :
    AbGrp.IsExactSeq (cyclicFG k hk).toAbGrp
      (cyclicFG (p * k) (Nat.mul_pos hp hk)).toAbGrp
      (cyclicFG p hp).toAbGrp := by
  let idx0 : Fin 1 := ⟨0, by omega⟩
  refine ⟨
    { toFun := fun x => (Fin.elim0, fun i =>
        ⟨p * (x.2 idx0).val, by
          have hi : i = idx0 := Fin.ext (by have := i.isLt; simp [cyclicFG] at this; omega)
          subst hi; exact Nat.mul_lt_mul_of_pos_left (x.2 idx0).isLt hp⟩)
      map_zero := by
        apply Prod.ext
        · funext j; exact Fin.elim0 j
        · funext i; apply Fin.ext; simp [FGAb.toAbGrp, cyclicFG]
      map_add := fun x y => by
        apply Prod.ext
        · funext j; exact Fin.elim0 j
        · funext i
          have hi : i = idx0 := Fin.ext (by have := i.isLt; simp [cyclicFG] at this; omega)
          subst hi
          apply Fin.ext
          show p * (((x.2 idx0).val + (y.2 idx0).val) % k) = (p * (x.2 idx0).val + p * (y.2 idx0).val) % (p * k)
          rw [← Nat.mul_add, Nat.mul_mod_mul_left] },
    { toFun := fun y => (Fin.elim0, fun i =>
        ⟨(y.2 idx0).val % p, by
          have hi : i = idx0 := Fin.ext (by have := i.isLt; simp [cyclicFG] at this; omega)
          subst hi; exact Nat.mod_lt _ hp⟩)
      map_zero := by
        apply Prod.ext
        · funext j; exact Fin.elim0 j
        · funext i; apply Fin.ext; simp [FGAb.toAbGrp, cyclicFG]
      map_add := fun x y => by
        apply Prod.ext
        · funext j; exact Fin.elim0 j
        · funext i
          have hi : i = idx0 := Fin.ext (by have := i.isLt; simp [cyclicFG] at this; omega)
          subst hi
          apply Fin.ext
          show ((x.2 idx0).val + (y.2 idx0).val) % (p * k) % p = ((x.2 idx0).val % p + (y.2 idx0).val % p) % p
          rw [Nat.mod_mul_right_mod, ← Nat.add_mod] },
    ?_, ?_, ?_⟩
  · intro x y hxy
    have h0 := congrArg (fun z => (z.2 idx0).val) hxy
    dsimp only at h0
    have heq : (x.2 idx0).val = (y.2 idx0).val := Nat.eq_of_mul_eq_mul_left hp h0
    apply Prod.ext
    · funext j; exact Fin.elim0 j
    · funext i
      have hi : i = idx0 := Fin.ext (by have := i.isLt; simp [cyclicFG] at this; omega)
      subst hi; exact Fin.ext heq
  · intro c
    refine ⟨(Fin.elim0, fun i =>
      ⟨(c.2 idx0).val, by
        have hi : i = idx0 := Fin.ext (by have := i.isLt; simp [cyclicFG] at this; omega)
        subst hi
        have hlt : (c.2 idx0).val < p := (c.2 idx0).isLt
        have hle : p ≤ p * k := Nat.le_mul_of_pos_right p hk
        show (c.2 idx0).val < p * k
        omega⟩), ?_⟩
    apply Prod.ext
    · funext j; exact Fin.elim0 j
    · funext i
      have hi : i = idx0 := Fin.ext (by have := i.isLt; simp [cyclicFG] at this; omega)
      subst hi; apply Fin.ext
      exact Nat.mod_eq_of_lt (c.2 idx0).isLt
  · intro b
    constructor
    · intro hb
      have h0 := congrArg (fun z => (z.2 idx0).val) hb
      dsimp only [FGAb.toAbGrp] at h0
      have hdiv : p ∣ (b.2 idx0).val := Nat.dvd_of_mod_eq_zero h0
      rcases hdiv with ⟨q, hq⟩
      have hqlt : q < k := by
        have hblt : (b.2 idx0).val < p * k := (b.2 idx0).isLt
        rw [hq] at hblt
        exact Nat.lt_of_mul_lt_mul_left hblt
      refine ⟨(Fin.elim0, fun i =>
        ⟨q, by
          have hi : i = idx0 := Fin.ext (by have := i.isLt; simp [cyclicFG] at this; omega)
          subst hi; exact hqlt⟩), ?_⟩
      apply Prod.ext
      · funext j; exact Fin.elim0 j
      · funext i
        have hi : i = idx0 := Fin.ext (by have := i.isLt; simp [cyclicFG] at this; omega)
        subst hi; apply Fin.ext; exact hq.symm
    · rintro ⟨a, rfl⟩
      apply Prod.ext
      · funext j; exact Fin.elim0 j
      · funext i
        have hi : i = idx0 := Fin.ext (by have := i.isLt; simp [cyclicFG] at this; omega)
        subst hi; apply Fin.ext
        exact Nat.mul_mod_right p (a.2 idx0).val

private lemma fgab_tors_cons_exact (m : Nat) (ms : List Nat)
    (hm : 0 < m) (hms : ∀ k ∈ ms, 0 < k) :
    AbGrp.IsExactSeq (cyclicFG m hm).toAbGrp
      (FGAb.mk 0 (m :: ms) (fun k hk => by
        rcases List.mem_cons.mp hk with rfl | h; exact hm; exact hms k h)).toAbGrp
      (FGAb.mk 0 ms hms).toAbGrp := by
  let idx0 : Fin 1 := ⟨0, by omega⟩
  refine ⟨
    { toFun := fun x => (Fin.elim0, fun i =>
        match i with
        | ⟨0, _⟩ => x.2 idx0
        | ⟨k + 1, hk⟩ => ⟨0, hms _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hk))⟩)
      map_zero := by
        apply Prod.ext
        · funext j; exact Fin.elim0 j
        · funext i; cases i with | mk v hv => cases v <;> rfl
      map_add := fun x y => by
        apply Prod.ext
        · funext j; exact Fin.elim0 j
        · funext i
          cases i with
          | mk v hv =>
            cases v with
            | zero => apply Fin.ext; rfl
            | succ k => apply Fin.ext; simp [FGAb.toAbGrp, cyclicMod] },
    { toFun := fun y => (Fin.elim0, fun i => y.2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      map_zero := by
        apply Prod.ext
        · funext j; exact Fin.elim0 j
        · funext i; rfl
      map_add := fun x y => by
        apply Prod.ext
        · funext j; exact Fin.elim0 j
        · funext i; rfl },
    ?_, ?_, ?_⟩
  · intro x y hxy
    have h0 := congrArg (fun z => z.2 ⟨0, by simp⟩) hxy
    apply Prod.ext
    · funext j; exact Fin.elim0 j
    · funext i
      have hi : i = idx0 := Fin.ext (by have := i.isLt; simp [cyclicFG] at this; omega)
      subst hi; exact h0
  · intro c
    refine ⟨(Fin.elim0, fun i =>
      match i with
      | ⟨0, _⟩ => ⟨0, hm⟩
      | ⟨k + 1, hk⟩ => c.2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩), ?_⟩
    apply Prod.ext
    · funext j; exact Fin.elim0 j
    · funext i; rfl
  · intro b
    constructor
    · intro hb
      refine ⟨(Fin.elim0, fun i =>
        ⟨(b.2 ⟨0, by simp⟩).val, by
          have hi : i = idx0 := Fin.ext (by have := i.isLt; simp [cyclicFG] at this; omega)
          subst hi; exact (b.2 ⟨0, by simp⟩).isLt⟩), ?_⟩
      apply Prod.ext
      · funext j; exact Fin.elim0 j
      · funext i
        cases i with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ k =>
            have hk := congrArg (fun z => z.2 ⟨k, Nat.lt_of_succ_lt_succ hv⟩) hb
            exact hk.symm
    · rintro ⟨a, rfl⟩
      apply Prod.ext
      · funext j; exact Fin.elim0 j
      · funext i; rfl

/-! ### Part 3: Balmer Spectrum Classification -/

private lemma prime_isRadical {n : Nat} (C : TruncSpectrumCat n) (P : C.Obj → Prop)
    (hP : IsPrimeThickTensorIdeal C P) : IsRadical C P := by
  intro X k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact fun h => h
    | succ k' =>
      intro h
      rcases hP.2.2 _ _ h with h1 | h2
      · exact ih (by omega) h1
      · exact h2

private lemma primeIdeal_isPrime {n : Nat} (C : TruncSpectrumCat n) (q : SpecZ) :
    IsPrimeThickTensorIdeal C (primeIdeal C q) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro X hX hsup
    exact (inSupport_iff_not_isZero_zero (C.pi0 X)).mp (C.isZero_pi0 X hX) q hsup
  · intro X Y hret hY hX
    exact hY (C.pi0_retract X Y q hret hX)
  · intro X Y Z hcof hX hZ hY
    rcases C.pi0_cofiber_ext X Y Z q hcof hY with h1 | h2
    · exact hX h1
    · exact hZ h2
  · intro X Y Z hcof _ hY hZ
    exact hY (C.pi0_cofiber_surj X Y Z q hcof hZ)
  · intro X Y hX hXY
    exact hX ((C.pi0_tensor X Y q).mp hXY).1
  · intro X Y hY hXY
    exact hY ((C.pi0_tensor X Y q).mp hXY).2
  · intro hU
    apply hU
    rw [C.unit_pi0]
    exact inSupport_int q
  · intro X Y hXY
    by_cases hX : primeIdeal C q X
    · exact Or.inl hX
    · right
      intro hY
      apply hXY
      rw [C.pi0_tensor]
      exact ⟨Classical.byContradiction hX, hY⟩

private lemma primeIdeal_inj {n : Nat} (C : TruncSpectrumCat n) (q₁ q₂ : SpecZ)
    (heq : ∀ X, primeIdeal C q₁ X ↔ primeIdeal C q₂ X) : q₁ = q₂ := by
  cases q₁ with
  | zero =>
    cases q₂ with
    | zero => rfl
    | prime p hp =>
      exfalso
      have h := (heq (C.EM (cyclicFG p (by have := hp.1; omega)))).mp
      simp only [primeIdeal, C.pi0_EM, inSupport_cyclicFG_zero, inSupport_cyclicFG_prime] at h
      exact h (fun x => x) (Nat.dvd_refl p)
  | prime p₁ hp₁ =>
    cases q₂ with
    | zero =>
      exfalso
      have h := (heq (C.EM (cyclicFG p₁ (by have := hp₁.1; omega)))).mpr
      simp only [primeIdeal, C.pi0_EM, inSupport_cyclicFG_zero, inSupport_cyclicFG_prime] at h
      exact h (fun x => x) (Nat.dvd_refl p₁)
    | prime p₂ hp₂ =>
      have h := (heq (C.EM (cyclicFG p₁ (by have := hp₁.1; omega))))
      simp only [primeIdeal, C.pi0_EM, inSupport_cyclicFG_prime] at h
      have hd : p₂ ∣ p₁ := Classical.byContradiction fun hnd => h.mpr hnd (Nat.dvd_refl p₁)
      have heqp : p₂ = p₁ := isPrime_dvd_prime hp₂ hp₁ hd
      subst heqp; rfl

private lemma prime_mem_cyclic_of_primes {n : Nat} (C : TruncSpectrumCat n) (P : C.Obj → Prop)
    (hP : IsPrimeThickTensorIdeal C P) :
    ∀ m (hm : 0 < m), (∀ p (hp : IsPrime p), p ∣ m → P (C.EM (cyclicFG p (by have := hp.1; omega)))) →
      P (C.EM (cyclicFG m hm)) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hpm
    by_cases hm1 : m = 1
    · subst hm1
      exact hP.1.1 _ (C.EM_zero _ ⟨rfl, fun k hk => by simp [cyclicFG] at hk; exact hk⟩)
    · rcases exists_prime_dvd m (by omega) with ⟨p, hp, hdiv⟩
      rcases hdiv with ⟨k, rfl⟩
      have hp_pos : 0 < p := by have := hp.1; omega
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left hm
      have hk_lt : k < p * k := by
        have := hp.1
        calc k = 1 * k := (Nat.one_mul k).symm
          _ < p * k := Nat.mul_lt_mul_of_pos_right (by omega) hk_pos
      have hPk : P (C.EM (cyclicFG k hk_pos)) :=
        ih k hk_lt hk_pos (fun q hq hqk => hpm q hq (Nat.dvd_trans hqk (Nat.dvd_mul_left k p)))
      have hPp : P (C.EM (cyclicFG p hp_pos)) := hpm p hp (Nat.dvd_mul_right p k)
      exact hP.1.2.2.1 _ _ _ (C.EM_exact_cofiber _ _ _ (fgab_cyclic_mul_exact p k hp_pos hk_pos)) hPk hPp

private lemma prime_mem_tors_of_mem {n : Nat} (C : TruncSpectrumCat n) (P : C.Obj → Prop)
    (hP : IsPrimeThickTensorIdeal C P) :
    ∀ (ms : List Nat) (hms : ∀ k ∈ ms, 0 < k),
      (∀ m (hm : m ∈ ms), P (C.EM (cyclicFG m (hms m hm)))) →
      P (C.EM ⟨0, ms, hms⟩)
  | [], _, _ => hP.1.1 _ (C.EM_zero _ ⟨rfl, fun _ h => nomatch h⟩)
  | m :: ms, hms, hall => by
    have hm : 0 < m := hms m (List.mem_cons_self ..)
    have hms' : ∀ k ∈ ms, 0 < k := fun k hk => hms k (List.mem_cons_of_mem m hk)
    have h1 : P (C.EM (cyclicFG m hm)) := hall m (List.mem_cons_self ..)
    have h2 : P (C.EM ⟨0, ms, hms'⟩) :=
      prime_mem_tors_of_mem C P hP ms hms' (fun k hk => hall k (List.mem_cons_of_mem m hk))
    exact hP.1.2.2.1 _ _ _ (C.EM_exact_cofiber _ _ _ (fgab_tors_cons_exact m ms hm hms')) h1 h2

private lemma prime_not_rank_pos {n : Nat} (C : TruncSpectrumCat n) (P : C.Obj → Prop)
    (hP : IsPrimeThickTensorIdeal C P) (X : C.Obj) (hr : 0 < (C.pi0 X).rank) : ¬ P X := by
  intro hPX
  have hRad := prime_isRadical C P hP
  have hEM : P (C.EM (C.pi0 X)) := ((part1_radical n C P hP.1 hRad).2 X).mp hPX
  have hInt : P (C.EM FGAb.int) :=
    hP.1.2.1 _ _ (C.EM_retract _ _ (fgab_int_retract_of_rank_pos (C.pi0 X) hr)) hEM
  have hUnit : P C.unit := by
    rw [(part1_radical n C P hP.1 hRad).2 C.unit, C.unit_pi0]
    exact hInt
  exact hP.2.1 hUnit

private lemma primeIdeal_surj {n : Nat} (C : TruncSpectrumCat n) (P : C.Obj → Prop)
    (hP : IsPrimeThickTensorIdeal C P) :
    ∃ q : SpecZ, (∀ X, P X ↔ primeIdeal C q X) ∧
      ∀ q' : SpecZ, (∀ X, P X ↔ primeIdeal C q' X) → q' = q := by
  have hRad := prime_isRadical C P hP
  have hpi0 : ∀ X, P X ↔ P (C.EM (C.pi0 X)) := (part1_radical n C P hP.1 hRad).2
  by_cases hall : ∀ p (hp : IsPrime p), P (C.EM (cyclicFG p (by have := hp.1; omega)))
  · refine ⟨SpecZ.zero, fun X => ?_, fun q' hq' =>
      primeIdeal_inj C q' SpecZ.zero (fun X => (hq' X).symm.trans ?_)⟩
    · constructor
      · intro hPX hsup
        exact prime_not_rank_pos C P hP X hsup hPX
      · intro h0
        have hr0 : (C.pi0 X).rank = 0 := by
          simp [primeIdeal, FGAb.inSupport] at h0; exact h0
        rw [hpi0 X]
        cases hA : C.pi0 X with
        | mk r ts hts =>
          simp only [hA] at hr0
          subst hr0
          exact prime_mem_tors_of_mem C P hP ts hts fun m hm =>
            prime_mem_cyclic_of_primes C P hP m (hts m hm) (fun p hp _ => hall p hp)
    · constructor
      · intro hPX hsup
        exact prime_not_rank_pos C P hP X hsup hPX
      · intro h0
        have hr0 : (C.pi0 X).rank = 0 := by
          simp [primeIdeal, FGAb.inSupport] at h0; exact h0
        rw [hpi0 X]
        cases hA : C.pi0 X with
        | mk r ts hts =>
          simp only [hA] at hr0
          subst hr0
          exact prime_mem_tors_of_mem C P hP ts hts fun m hm =>
            prime_mem_cyclic_of_primes C P hP m (hts m hm) (fun p hp _ => hall p hp)
  · have hex : ∃ p, ∃ hp : IsPrime p, ¬ P (C.EM (cyclicFG p (by have := hp.1; omega))) := by
      apply Classical.byContradiction
      intro hno
      apply hall
      intro p hp
      apply Classical.byContradiction
      intro hnp
      exact hno ⟨p, hp, hnp⟩
    rcases hex with ⟨p, hp, hnp⟩
    have hp_pos : 0 < p := by have := hp.1; omega
    have hother : ∀ q (hq : IsPrime q), q ≠ p → P (C.EM (cyclicFG q (by have := hq.1; omega))) := by
      intro q hq hne
      have hq_pos : 0 < q := by have := hq.1; omega
      have hZ : FGAb.IsZero (FGAb.tensor (cyclicFG p hp_pos) (cyclicFG q hq_pos)) := by
        refine ⟨rfl, fun k hk => ?_⟩
        simp only [FGAb.tensor, cyclicFG, List.replicate_zero, List.flatten_nil, List.nil_append,
          List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
          List.mem_singleton] at hk
        rw [hk]
        exact isPrime_gcd_eq_one hp hq hne.symm
      have hPt : P (C.tensor (C.EM (cyclicFG p hp_pos)) (C.EM (cyclicFG q hq_pos))) :=
        hP.1.2.1 _ _ (C.EM_tensor _ _).2 (hP.1.1 _ (C.EM_zero _ hZ))
      rcases hP.2.2 _ _ hPt with h1 | h2
      · exact (hnp h1).elim
      · exact h2
    have hiff : ∀ X, P X ↔ primeIdeal C (SpecZ.prime p hp) X := by
      intro X
      constructor
      · intro hPX hsup
        rcases hsup with hr | ⟨m, hm, hpm⟩
        · exact prime_not_rank_pos C P hP X hr hPX
        · have hPm : P (C.EM (cyclicFG m ((C.pi0 X).tors_pos m hm))) :=
            hP.1.2.1 _ _ (C.EM_retract _ _ (fgab_cyclic_retract_of_mem_tors (C.pi0 X) m hm))
              ((hpi0 X).mp hPX)
          have hPt : P (C.tensor (C.EM (cyclicFG m ((C.pi0 X).tors_pos m hm))) (C.EM (cyclicFG p hp_pos))) :=
            hP.1.2.2.2.2.1 _ _ hPm
          have hPem : P (C.EM (FGAb.tensor (cyclicFG m ((C.pi0 X).tors_pos m hm)) (cyclicFG p hp_pos))) :=
            hP.1.2.1 _ _ (C.EM_tensor _ _).1 hPt
          have heqT : FGAb.tensor (cyclicFG m ((C.pi0 X).tors_pos m hm)) (cyclicFG p hp_pos) = cyclicFG p hp_pos := by
            cases hT : FGAb.tensor (cyclicFG m ((C.pi0 X).tors_pos m hm)) (cyclicFG p hp_pos) with
            | mk r ts hts =>
              have hr0 : r = 0 := by
                have := congrArg FGAb.rank hT; simpa [FGAb.tensor, cyclicFG] using this.symm
              have hts0 : ts = [p] := by
                have := congrArg FGAb.tors hT
                simp only [FGAb.tensor, cyclicFG, List.replicate_zero, List.flatten_nil, List.nil_append,
                  List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil] at this
                rw [← this, isPrime_gcd_eq_self hpm]
              subst hr0; subst hts0; rfl
          rw [heqT] at hPem
          exact hnp hPem
      · intro hnot
        have hr0 : (C.pi0 X).rank = 0 := by
          apply Classical.byContradiction
          intro hne
          exact hnot (Or.inl (by omega))
        have hndvd : ∀ m ∈ (C.pi0 X).tors, ¬ (p ∣ m) := fun m hm hpm =>
          hnot (Or.inr ⟨m, hm, hpm⟩)
        rw [hpi0 X]
        cases hA : C.pi0 X with
        | mk r ts hts =>
          simp only [hA] at hr0 hndvd
          subst hr0
          exact prime_mem_tors_of_mem C P hP ts hts fun m hm =>
            prime_mem_cyclic_of_primes C P hP m (hts m hm) fun q hq hqm =>
              if hqp : q = p then (hndvd m hm (hqp ▸ hqm)).elim else hother q hq hqp
    exact ⟨SpecZ.prime p hp, hiff, fun q' hq' =>
      primeIdeal_inj C q' (SpecZ.prime p hp) (fun X => (hq' X).symm.trans (hiff X))⟩

private lemma primeIdeal_specializes {n : Nat} (C : TruncSpectrumCat n) (q₁ q₂ : SpecZ) :
    (∀ X, primeIdeal C q₁ X → primeIdeal C q₂ X) ↔ SpecZ.specializes q₂ q₁ := by
  constructor
  · intro h
    cases q₂ with
    | zero => exact Or.inr rfl
    | prime p₂ hp₂ =>
      cases q₁ with
      | zero =>
        exfalso
        have h1 := h (C.EM (cyclicFG p₂ (by have := hp₂.1; omega)))
        simp only [primeIdeal, C.pi0_EM, inSupport_cyclicFG_zero, inSupport_cyclicFG_prime] at h1
        exact h1 (fun x => x) (Nat.dvd_refl p₂)
      | prime p₁ hp₁ =>
        have h1 := h (C.EM (cyclicFG p₂ (by have := hp₂.1; omega)))
        simp only [primeIdeal, C.pi0_EM, inSupport_cyclicFG_prime] at h1
        have hd : p₁ ∣ p₂ := Classical.byContradiction fun hnd => h1 hnd (Nat.dvd_refl p₂)
        have heq : p₁ = p₂ := isPrime_dvd_prime hp₁ hp₂ hd
        subst heq; exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact fun _ h => h
    · intro X hX hsup
      apply hX
      cases q₁ with
      | zero => exact hsup
      | prime p hp => exact Or.inl hsup

/-! ### Part 4: Concrete Realization of `TruncSpectrumCat n` -/

private def natMulAb (G : AbGrp) : Nat → G.Carrier → G.Carrier
  | 0, _ => G.zero
  | k + 1, x => G.add (natMulAb G k x) x

private lemma abHom_map_natMul {A B : AbGrp} (f : AbHom A B) (k : Nat) (x : A.Carrier) :
    f.toFun (natMulAb A k x) = natMulAb B k (f.toFun x) := by
  induction k with
  | zero => exact f.map_zero
  | succ k ih =>
    simp only [natMulAb, f.map_add, ih]

private lemma natMulAb_fgab_fst (A : FGAb) (k : Nat) (x : A.toAbGrp.Carrier) (j : Fin A.rank) :
    (natMulAb A.toAbGrp k x).1 j = (k : Int) * x.1 j := by
  induction k with
  | zero => simp [natMulAb, FGAb.toAbGrp]
  | succ k ih =>
    change (natMulAb A.toAbGrp k x).1 j + x.1 j = _
    rw [ih, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]

private lemma natMulAb_fgab_snd (A : FGAb) (k : Nat) (x : A.toAbGrp.Carrier) (i : Fin A.tors.length) :
    ((natMulAb A.toAbGrp k x).2 i).val = (k * (x.2 i).val) % A.tors[i] := by
  induction k with
  | zero => simp [natMulAb, FGAb.toAbGrp]
  | succ k ih =>
    change (((natMulAb A.toAbGrp k x).2 i).val + (x.2 i).val) % A.tors[i] = _
    rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.succ_mul]

private lemma fgab_torsion_order (A : FGAb) (hr : A.rank = 0) :
    ∃ M : Nat, 0 < M ∧ ∀ x : A.toAbGrp.Carrier, natMulAb A.toAbGrp M x = A.toAbGrp.zero := by
  let M := A.tors.foldl (· * ·) 1
  have hM_pos : ∀ l : List Nat, (∀ m ∈ l, 0 < m) → ∀ acc, 0 < acc → 0 < l.foldl (· * ·) acc := by
    intro l
    induction l with
    | nil => intro _ acc hacc; exact hacc
    | cons a t ih =>
      intro hl acc hacc
      exact ih (fun m hm => hl m (List.mem_cons_of_mem a hm)) (acc * a)
        (Nat.mul_pos hacc (hl a (List.mem_cons_self ..)))
  have hM_dvd : ∀ l : List Nat, ∀ acc m, m ∈ l → m ∣ l.foldl (· * ·) acc := by
    intro l
    induction l with
    | nil => intro _ _ h; nomatch h
    | cons a t ih =>
      intro acc m hm
      rcases List.mem_cons.mp hm with rfl | ht
      · have hfold : ∀ l' : List Nat, ∀ acc', acc' ∣ l'.foldl (· * ·) acc' := by
          intro l'
          induction l' with
          | nil => intro acc'; exact Nat.dvd_refl acc'
          | cons b s ih' =>
            intro acc'
            exact Nat.dvd_trans (Nat.dvd_mul_right acc' b) (ih' (acc' * b))
        exact Nat.dvd_trans (Nat.dvd_mul_left m acc) (hfold t (acc * m))
      · exact ih (acc * a) m ht
  refine ⟨M, hM_pos A.tors A.tors_pos 1 (by omega), fun x => ?_⟩
  apply Prod.ext
  · funext j; exact (Nat.not_lt_zero j.val (hr ▸ j.isLt)).elim
  · funext i
    apply Fin.ext
    rw [natMulAb_fgab_snd]
    have hd : A.tors[i] ∣ M := hM_dvd A.tors 1 A.tors[i] (List.getElem_mem i.isLt)
    rcases hd with ⟨q, hq⟩
    rw [hq, Nat.mul_assoc, Nat.mul_mod_right]
    rfl

private lemma abHom_inj_inSupport {A B : FGAb} (f : AbHom A.toAbGrp B.toAbGrp)
    (hinj : ∀ x y, f.toFun x = f.toFun y → x = y) (q : SpecZ) :
    FGAb.inSupport A q → FGAb.inSupport B q := by
  cases q with
  | zero =>
    intro hA
    apply Classical.byContradiction
    intro hB
    have hBr : B.rank = 0 := by simp [FGAb.inSupport] at hB; exact hB
    rcases fgab_torsion_order B hBr with ⟨M, hMpos, hM⟩
    let x0 : A.toAbGrp.Carrier := (fun j => if j.val = 0 then 1 else 0,
      fun i => ⟨0, A.tors_pos _ (List.getElem_mem i.isLt)⟩)
    have hfx : f.toFun (natMulAb A.toAbGrp M x0) = f.toFun A.toAbGrp.zero := by
      rw [abHom_map_natMul, hM, f.map_zero]
    have hx : natMulAb A.toAbGrp M x0 = A.toAbGrp.zero := hinj _ _ hfx
    have h0 := congrArg (fun z => z.1 ⟨0, hA⟩) hx
    rw [natMulAb_fgab_fst] at h0
    simp [x0, FGAb.toAbGrp] at h0
    omega
  | prime p hp =>
    intro hA
    apply Classical.byContradiction
    intro hB
    have hBr : B.rank = 0 := by
      apply Classical.byContradiction fun hne => hB (Or.inl (by omega))
    have hBndvd : ∀ m ∈ B.tors, ¬ (p ∣ m) := fun m hm hpm => hB (Or.inr ⟨m, hm, hpm⟩)
    have hB_p_inj : ∀ y : B.toAbGrp.Carrier, natMulAb B.toAbGrp p y = B.toAbGrp.zero → y = B.toAbGrp.zero := by
      intro y hy
      apply Prod.ext
      · funext j; exact (Nat.not_lt_zero j.val (hBr ▸ j.isLt)).elim
      · funext i
        apply Fin.ext
        have hi := congrArg (fun z => (z.2 i).val) hy
        rw [natMulAb_fgab_snd] at hi
        simp only [FGAb.toAbGrp] at hi
        have hd : B.tors[i] ∣ p * (y.2 i).val := Nat.dvd_of_mod_eq_zero hi
        have hcop : Nat.Coprime (B.tors[i]) p := by
          rw [Nat.coprime_comm]
          rcases hp.2 (Nat.gcd p B.tors[i]) (Nat.gcd_dvd_left p B.tors[i]) with h1 | h2
          · exact h1
          · exfalso
            have hpm : p ∣ B.tors[i] := h2 ▸ Nat.gcd_dvd_right p B.tors[i]
            exact hBndvd B.tors[i] (List.getElem_mem i.isLt) hpm
        have hdy : B.tors[i] ∣ (y.2 i).val := hcop.dvd_of_dvd_mul_left hd
        exact Nat.eq_zero_of_dvd_of_lt hdy (y.2 i).isLt
    rcases hA with hr | ⟨m, hm, hpm⟩
    · rcases fgab_torsion_order B hBr with ⟨M, hMpos, hM⟩
      let x0 : A.toAbGrp.Carrier := (fun j => if j.val = 0 then 1 else 0,
        fun i => ⟨0, A.tors_pos _ (List.getElem_mem i.isLt)⟩)
      have hx : natMulAb A.toAbGrp M x0 = A.toAbGrp.zero :=
        hinj _ _ (by rw [abHom_map_natMul, hM, f.map_zero])
      have h0 := congrArg (fun z => z.1 ⟨0, hr⟩) hx
      rw [natMulAb_fgab_fst] at h0
      simp [x0, FGAb.toAbGrp] at h0
      omega
    · rcases List.getElem_of_mem hm with ⟨idx, hidx, rfl⟩
      rcases hpm with ⟨k, hk⟩
      have hp_pos : 0 < p := by have := hp.1; omega
      have hk_pos : 0 < k := by
        have hpos := A.tors_pos _ (List.getElem_mem hidx)
        rw [hk] at hpos; exact Nat.pos_of_mul_pos_left hpos
      have hk_lt : k < A.tors[idx] := by
        rw [hk]
        have := hp.1
        calc k = 1 * k := (Nat.one_mul k).symm
          _ < p * k := Nat.mul_lt_mul_of_pos_right (by omega) hk_pos
      let x0 : A.toAbGrp.Carrier := (fun _ => 0, fun i =>
        if h : i.val = idx then ⟨k, by have hi : i = ⟨idx, hidx⟩ := Fin.ext h; subst hi; exact hk_lt⟩
        else ⟨0, A.tors_pos _ (List.getElem_mem i.isLt)⟩)
      have hpx0 : natMulAb A.toAbGrp p x0 = A.toAbGrp.zero := by
        apply Prod.ext
        · funext j; rw [natMulAb_fgab_fst]; simp [x0, FGAb.toAbGrp]
        · funext i
          apply Fin.ext
          rw [natMulAb_fgab_snd]
          by_cases h : i.val = idx
          · subst h; simp only [x0, ↓reduceDIte, FGAb.toAbGrp]; rw [← hk]; exact Nat.mod_self _
          · simp [x0, h, FGAb.toAbGrp]
      have hfx : f.toFun x0 = B.toAbGrp.zero :=
        hB_p_inj (f.toFun x0) (by rw [← abHom_map_natMul, hpx0, f.map_zero])
      have hx0 : x0 = A.toAbGrp.zero := hinj _ _ (by rw [hfx, f.map_zero])
      have h0 := congrArg (fun z => (z.2 ⟨idx, hidx⟩).val) hx0
      simp [x0, FGAb.toAbGrp] at h0
      omega

private lemma abHom_surj_inSupport {B C : FGAb} (g : AbHom B.toAbGrp C.toAbGrp)
    (hsurj : ∀ c, ∃ b, g.toFun b = c) (q : SpecZ) :
    FGAb.inSupport C q → FGAb.inSupport B q := by
  cases q with
  | zero =>
    intro hC
    apply Classical.byContradiction
    intro hB
    have hBr : B.rank = 0 := by simp [FGAb.inSupport] at hB; exact hB
    rcases fgab_torsion_order B hBr with ⟨M, hMpos, hM⟩
    let c0 : C.toAbGrp.Carrier := (fun j => if j.val = 0 then 1 else 0,
      fun i => ⟨0, C.tors_pos _ (List.getElem_mem i.isLt)⟩)
    rcases hsurj c0 with ⟨b, hb⟩
    have hc : natMulAb C.toAbGrp M c0 = C.toAbGrp.zero := by
      rw [← hb, ← abHom_map_natMul, hM, g.map_zero]
    have h0 := congrArg (fun z => z.1 ⟨0, hC⟩) hc
    rw [natMulAb_fgab_fst] at h0
    simp [c0, FGAb.toAbGrp] at h0
    omega
  | prime p hp =>
    intro hC
    apply Classical.byContradiction
    intro hB
    have hBr : B.rank = 0 := by
      apply Classical.byContradiction fun hne => hB (Or.inl (by omega))
    have hBndvd : ∀ m ∈ B.tors, ¬ (p ∣ m) := fun m hm hpm => hB (Or.inr ⟨m, hm, hpm⟩)
    -- Every element of B is divisible by p (since gcd(p, M) = 1 where M kills B)!
    rcases fgab_torsion_order B hBr with ⟨M, hMpos, hM⟩
    -- Actually M = foldl (*) 1 B.tors, so ¬ (p ∣ M)!
    -- Better: directly construct M' = foldl (*) 1 B.tors and show ¬ (p ∣ M')!
    have hM_not_dvd : ∃ M : Nat, 0 < M ∧ ¬ (p ∣ M) ∧ ∀ x : B.toAbGrp.Carrier, natMulAb B.toAbGrp M x = B.toAbGrp.zero := by
      let M0 := B.tors.foldl (· * ·) 1
      have hprod : ∀ l : List Nat, (∀ m ∈ l, 0 < m) → (∀ m ∈ l, ¬ (p ∣ m)) →
          ∀ acc, 0 < acc → ¬ (p ∣ acc) → 0 < l.foldl (· * ·) acc ∧ ¬ (p ∣ l.foldl (· * ·) acc) := by
        intro l
        induction l with
        | nil => intro _ _ acc h1 h2; exact ⟨h1, h2⟩
        | cons a t ih =>
          intro hpos hnd acc h1 h2
          apply ih (fun m hm => hpos m (List.mem_cons_of_mem a hm))
            (fun m hm => hnd m (List.mem_cons_of_mem a hm))
            (acc * a) (Nat.mul_pos h1 (hpos a (List.mem_cons_self ..)))
          intro hd
          have hcop : Nat.Coprime p acc := by
            rcases hp.2 (Nat.gcd p acc) (Nat.gcd_dvd_left p acc) with h | h
            · exact h
            · exact (h2 (h ▸ Nat.gcd_dvd_right p acc)).elim
          exact hnd a (List.mem_cons_self ..) (hcop.dvd_of_dvd_mul_left hd)
      have hM0 := hprod B.tors B.tors_pos hBndvd 1 (by omega) (isPrime_not_dvd_one hp)
      refine ⟨M0, hM0.1, hM0.2, fun x => ?_⟩
      have hM_dvd : ∀ l : List Nat, ∀ acc m, m ∈ l → m ∣ l.foldl (· * ·) acc := by
        intro l
        induction l with
        | nil => intro _ _ h; nomatch h
        | cons a t ih =>
          intro acc m hm
          rcases List.mem_cons.mp hm with rfl | ht
          · have hfold : ∀ l' : List Nat, ∀ acc', acc' ∣ l'.foldl (· * ·) acc' := by
              intro l'
              induction l' with
              | nil => intro acc'; exact Nat.dvd_refl acc'
              | cons b s ih' => intro acc'; exact Nat.dvd_trans (Nat.dvd_mul_right acc' b) (ih' (acc' * b))
            exact Nat.dvd_trans (Nat.dvd_mul_left m acc) (hfold t (acc * m))
          · exact ih (acc * a) m ht
      apply Prod.ext
      · funext j; exact (Nat.not_lt_zero j.val (hBr ▸ j.isLt)).elim
      · funext i
        apply Fin.ext
        rw [natMulAb_fgab_snd]
        rcases hM_dvd B.tors 1 B.tors[i] (List.getElem_mem i.isLt) with ⟨q, hq⟩
        rw [show M0 = B.tors[i] * q from hq, Nat.mul_assoc, Nat.mul_mod_right]; rfl
    rcases hM_not_dvd with ⟨M0, hM0pos, hM0ndvd, hM0kill⟩
    rcases hC with hr | ⟨m, hm, hpm⟩
    · let c0 : C.toAbGrp.Carrier := (fun j => if j.val = 0 then 1 else 0,
        fun i => ⟨0, C.tors_pos _ (List.getElem_mem i.isLt)⟩)
      rcases hsurj c0 with ⟨b, hb⟩
      have hc : natMulAb C.toAbGrp M0 c0 = C.toAbGrp.zero := by
        rw [← hb, ← abHom_map_natMul, hM0kill, g.map_zero]
      have h0 := congrArg (fun z => z.1 ⟨0, hr⟩) hc
      rw [natMulAb_fgab_fst] at h0
      simp [c0, FGAb.toAbGrp] at h0
      omega
    · rcases List.getElem_of_mem hm with ⟨idx, hidx, rfl⟩
      have hm_gt1 : 1 < C.tors[idx] := by
        have := Nat.le_of_dvd (C.tors_pos _ (List.getElem_mem hidx)) hpm
        have := hp.1; omega
      let c0 : C.toAbGrp.Carrier := (fun _ => 0, fun i =>
        if h : i.val = idx then ⟨1, by have hi : i = ⟨idx, hidx⟩ := Fin.ext h; subst hi; exact hm_gt1⟩
        else ⟨0, C.tors_pos _ (List.getElem_mem i.isLt)⟩)
      rcases hsurj c0 with ⟨b, hb⟩
      have hc : natMulAb C.toAbGrp M0 c0 = C.toAbGrp.zero := by
        rw [← hb, ← abHom_map_natMul, hM0kill, g.map_zero]
      have h0 := congrArg (fun z => (z.2 ⟨idx, hidx⟩).val) hc
      rw [natMulAb_fgab_snd] at h0
      simp only [c0, ↓reduceDIte, Nat.mul_one, FGAb.toAbGrp] at h0
      have hd : C.tors[idx] ∣ M0 := Nat.dvd_of_mod_eq_zero h0
      exact hM0ndvd (Nat.dvd_trans hpm hd)

private lemma abGrp_exact_ext_inSupport {A B C : FGAb}
    (hex : AbGrp.IsExactSeq A.toAbGrp B.toAbGrp C.toAbGrp) (q : SpecZ) :
    FGAb.inSupport B q → FGAb.inSupport A q ∨ FGAb.inSupport C q := by
  rcases hex with ⟨f, g, _, _, hker⟩
  intro hB
  apply Classical.byContradiction
  intro hnot
  have hnotA : ¬ FGAb.inSupport A q := fun h => hnot (Or.inl h)
  have hnotC : ¬ FGAb.inSupport C q := fun h => hnot (Or.inr h)
  cases q with
  | zero =>
    have hAr : A.rank = 0 := by simp [FGAb.inSupport] at hnotA; exact hnotA
    have hCr : C.rank = 0 := by simp [FGAb.inSupport] at hnotC; exact hnotC
    rcases fgab_torsion_order A hAr with ⟨MA, hMApos, hMA⟩
    rcases fgab_torsion_order C hCr with ⟨MC, hMCpos, hMC⟩
    let b0 : B.toAbGrp.Carrier := (fun j => if j.val = 0 then 1 else 0,
      fun i => ⟨0, B.tors_pos _ (List.getElem_mem i.isLt)⟩)
    have hgb : g.toFun (natMulAb B.toAbGrp MC b0) = C.toAbGrp.zero := by
      rw [abHom_map_natMul, hMC]
    rcases (hker _).mp hgb with ⟨a, ha⟩
    have hkill : natMulAb B.toAbGrp MA (natMulAb B.toAbGrp MC b0) = B.toAbGrp.zero := by
      rw [← ha, ← abHom_map_natMul, hMA, f.map_zero]
    have h0 := congrArg (fun z => z.1 ⟨0, hB⟩) hkill
    rw [natMulAb_fgab_fst, natMulAb_fgab_fst] at h0
    simp [b0, FGAb.toAbGrp] at h0
    have : 0 < MA * MC := Nat.mul_pos hMApos hMCpos
    omega
  | prime p hp =>
    have hAr : A.rank = 0 := by apply Classical.byContradiction fun hne => hnotA (Or.inl (by omega))
    have hCr : C.rank = 0 := by apply Classical.byContradiction fun hne => hnotC (Or.inl (by omega))
    have hAndvd : ∀ m ∈ A.tors, ¬ (p ∣ m) := fun m hm hpm => hnotA (Or.inr ⟨m, hm, hpm⟩)
    have hCndvd : ∀ m ∈ C.tors, ¬ (p ∣ m) := fun m hm hpm => hnotC (Or.inr ⟨m, hm, hpm⟩)
    have mkKill : ∀ (X : FGAb), X.rank = 0 → (∀ m ∈ X.tors, ¬ (p ∣ m)) →
        ∃ M : Nat, 0 < M ∧ ¬ (p ∣ M) ∧ ∀ x : X.toAbGrp.Carrier, natMulAb X.toAbGrp M x = X.toAbGrp.zero := by
      intro X hXr hXnd
      let M0 := X.tors.foldl (· * ·) 1
      have hprod : ∀ l : List Nat, (∀ m ∈ l, 0 < m) → (∀ m ∈ l, ¬ (p ∣ m)) →
          ∀ acc, 0 < acc → ¬ (p ∣ acc) → 0 < l.foldl (· * ·) acc ∧ ¬ (p ∣ l.foldl (· * ·) acc) := by
        intro l
        induction l with
        | nil => intro _ _ acc h1 h2; exact ⟨h1, h2⟩
        | cons a t ih =>
          intro hpos hnd acc h1 h2
          apply ih (fun m hm => hpos m (List.mem_cons_of_mem a hm))
            (fun m hm => hnd m (List.mem_cons_of_mem a hm))
            (acc * a) (Nat.mul_pos h1 (hpos a (List.mem_cons_self ..)))
          intro hd
          have hcop : Nat.Coprime p acc := by
            rcases hp.2 (Nat.gcd p acc) (Nat.gcd_dvd_left p acc) with h | h
            · exact h
            · exact (h2 (h ▸ Nat.gcd_dvd_right p acc)).elim
          exact hnd a (List.mem_cons_self ..) (hcop.dvd_of_dvd_mul_left hd)
      have hM0 := hprod X.tors X.tors_pos hXnd 1 (by omega) (isPrime_not_dvd_one hp)
      refine ⟨M0, hM0.1, hM0.2, fun x => ?_⟩
      have hM_dvd : ∀ l : List Nat, ∀ acc m, m ∈ l → m ∣ l.foldl (· * ·) acc := by
        intro l
        induction l with
        | nil => intro _ _ h; nomatch h
        | cons a t ih =>
          intro acc m hm
          rcases List.mem_cons.mp hm with rfl | ht
          · have hfold : ∀ l' : List Nat, ∀ acc', acc' ∣ l'.foldl (· * ·) acc' := by
              intro l'
              induction l' with
              | nil => intro acc'; exact Nat.dvd_refl acc'
              | cons b s ih' => intro acc'; exact Nat.dvd_trans (Nat.dvd_mul_right acc' b) (ih' (acc' * b))
            exact Nat.dvd_trans (Nat.dvd_mul_left m acc) (hfold t (acc * m))
          · exact ih (acc * a) m ht
      apply Prod.ext
      · funext j; exact (Nat.not_lt_zero j.val (hXr ▸ j.isLt)).elim
      · funext i
        apply Fin.ext
        rw [natMulAb_fgab_snd]
        rcases hM_dvd X.tors 1 X.tors[i] (List.getElem_mem i.isLt) with ⟨q, hq⟩
        rw [show M0 = X.tors[i] * q from hq, Nat.mul_assoc, Nat.mul_mod_right]; rfl
    rcases mkKill A hAr hAndvd with ⟨MA, hMApos, hMAnd, hMA⟩
    rcases mkKill C hCr hCndvd with ⟨MC, hMCpos, hMCnd, hMC⟩
    have hnotp : ¬ (p ∣ MA * MC) := by
      intro hd
      have hcop : Nat.Coprime p MA := by
        rcases hp.2 (Nat.gcd p MA) (Nat.gcd_dvd_left p MA) with h | h
        · exact h
        · exact (hMAnd (h ▸ Nat.gcd_dvd_right p MA)).elim
      exact hMCnd (hcop.dvd_of_dvd_mul_left hd)
    rcases hB with hr | ⟨m, hm, hpm⟩
    · let b0 : B.toAbGrp.Carrier := (fun j => if j.val = 0 then 1 else 0,
        fun i => ⟨0, B.tors_pos _ (List.getElem_mem i.isLt)⟩)
      have hgb : g.toFun (natMulAb B.toAbGrp MC b0) = C.toAbGrp.zero := by
        rw [abHom_map_natMul, hMC]
      rcases (hker _).mp hgb with ⟨a, ha⟩
      have hkill : natMulAb B.toAbGrp MA (natMulAb B.toAbGrp MC b0) = B.toAbGrp.zero := by
        rw [← ha, ← abHom_map_natMul, hMA, f.map_zero]
      have h0 := congrArg (fun z => z.1 ⟨0, hr⟩) hkill
      rw [natMulAb_fgab_fst, natMulAb_fgab_fst] at h0
      simp [b0, FGAb.toAbGrp] at h0
      have : 0 < MA * MC := Nat.mul_pos hMApos hMCpos
      omega
    · rcases List.getElem_of_mem hm with ⟨idx, hidx, rfl⟩
      have hm_gt1 : 1 < B.tors[idx] := by
        have := Nat.le_of_dvd (B.tors_pos _ (List.getElem_mem hidx)) hpm
        have := hp.1; omega
      let b0 : B.toAbGrp.Carrier := (fun _ => 0, fun i =>
        if h : i.val = idx then ⟨1, by have hi : i = ⟨idx, hidx⟩ := Fin.ext h; subst hi; exact hm_gt1⟩
        else ⟨0, B.tors_pos _ (List.getElem_mem i.isLt)⟩)
      have hgb : g.toFun (natMulAb B.toAbGrp MC b0) = C.toAbGrp.zero := by
        rw [abHom_map_natMul, hMC]
      rcases (hker _).mp hgb with ⟨a, ha⟩
      have hkill : natMulAb B.toAbGrp MA (natMulAb B.toAbGrp MC b0) = B.toAbGrp.zero := by
        rw [← ha, ← abHom_map_natMul, hMA, f.map_zero]
      have h0 := congrArg (fun z => (z.2 ⟨idx, hidx⟩).val) hkill
      rw [natMulAb_fgab_snd, natMulAb_fgab_snd] at h0
      simp only [b0, ↓reduceDIte, Nat.mul_one, FGAb.toAbGrp] at h0
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at h0
      have hd : B.tors[idx] ∣ MA * MC := Nat.dvd_of_mod_eq_zero h0
      exact hnotp (Nat.dvd_trans hpm hd)

private def modelTensorDeg {n : Nat} (X Y : Fin (n + 1) → FGAb) (k : Fin (n + 1)) : FGAb :=
  (List.range (k.val + 1)).foldl
    (fun acc i =>
      if h : i ≤ k.val then
        FGAb.directSum acc (FGAb.tensor (X ⟨i, Nat.lt_of_le_of_lt h k.isLt⟩)
          (Y ⟨k.val - i, by omega⟩))
      else acc)
    FGAb.zero

private lemma inSupport_foldl_directSum {α : Type} (l : List α) (f : α → FGAb) (init : FGAb) (q : SpecZ) :
    FGAb.inSupport (l.foldl (fun acc a => FGAb.directSum acc (f a)) init) q ↔
      FGAb.inSupport init q ∨ ∃ a ∈ l, FGAb.inSupport (f a) q := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih, inSupport_directSum]
    constructor
    · rintro ((h1 | h2) | ⟨b, hb, hfb⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨a, Or.inl rfl, h2⟩
      · exact Or.inr ⟨b, Or.inr hb, hfb⟩
    · rintro (h1 | ⟨b, rfl | hb, hfb⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr hfb)
      · exact Or.inr ⟨b, hb, hfb⟩

private lemma inSupport_modelTensorDeg {n : Nat} (X Y : Fin (n + 1) → FGAb) (k : Fin (n + 1)) (q : SpecZ) :
    FGAb.inSupport (modelTensorDeg X Y k) q ↔
      ∃ (i : Nat) (hi : i ≤ k.val),
        FGAb.inSupport (X ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩) q ∧
        FGAb.inSupport (Y ⟨k.val - i, by omega⟩) q := by
  unfold modelTensorDeg
  have hstep : ∀ l : List Nat, ∀ init : FGAb,
      FGAb.inSupport (l.foldl (fun acc i =>
        if h : i ≤ k.val then
          FGAb.directSum acc (FGAb.tensor (X ⟨i, Nat.lt_of_le_of_lt h k.isLt⟩) (Y ⟨k.val - i, by omega⟩))
        else acc) init) q ↔
      FGAb.inSupport init q ∨ ∃ i ∈ l, ∃ hi : i ≤ k.val,
        FGAb.inSupport (X ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩) q ∧
        FGAb.inSupport (Y ⟨k.val - i, by omega⟩) q := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      by_cases h : a ≤ k.val
      · simp only [h, ↓reduceDIte, inSupport_directSum, inSupport_tensor]
        constructor
        · rintro ((h1 | ⟨hX, hY⟩) | ⟨b, hb, hbk, hXb, hYb⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨a, Or.inl rfl, h, hX, hY⟩
          · exact Or.inr ⟨b, Or.inr hb, hbk, hXb, hYb⟩
        · rintro (h1 | ⟨b, rfl | hb, hbk, hXb, hYb⟩)
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr ⟨hXb, hYb⟩)
          · exact Or.inr ⟨b, hb, hbk, hXb, hYb⟩
      · simp only [h, ↓reduceDIte]
        constructor
        · rintro (h1 | ⟨b, hb, hbk, hXb, hYb⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨b, Or.inr hb, hbk, hXb, hYb⟩
        · rintro (h1 | ⟨b, rfl | hb, hbk, hXb, hYb⟩)
          · exact Or.inl h1
          · exact (h hbk).elim
          · exact Or.inr ⟨b, hb, hbk, hXb, hYb⟩
  rw [hstep]
  have h0 : ¬ FGAb.inSupport FGAb.zero q := (inSupport_iff_not_isZero_zero FGAb.zero).mp fgab_zero_isZero q
  simp only [h0, false_or, List.mem_range]
  constructor
  · rintro ⟨i, _, hi, hX, hY⟩; exact ⟨i, hi, hX, hY⟩
  · rintro ⟨i, hi, hX, hY⟩; exact ⟨i, by omega, hi, hX, hY⟩

private def concreteModel (n : Nat) : TruncSpectrumCat n where
  Obj := Fin (n + 1) → FGAb
  zero := fun _ => FGAb.zero
  unit := fun i => if i.val = 0 then FGAb.int else FGAb.zero
  tensor := modelTensorDeg
  oplus := fun X Y i => FGAb.directSum (X i) (Y i)
  IsZero := fun X => ∀ i : Fin (n + 1), FGAb.IsZero (X i)
  IsRetract := fun X Y => ∀ i : Fin (n + 1), ∀ q : SpecZ, FGAb.inSupport (X i) q → FGAb.inSupport (Y i) q
  IsCofiberSeq := fun X Y Z =>
    (∀ q, FGAb.inSupport (Z ⟨0, Nat.zero_lt_succ n⟩) q → FGAb.inSupport (Y ⟨0, Nat.zero_lt_succ n⟩) q) ∧
    (∀ i : Fin (n + 1), ∀ q, FGAb.inSupport (Y i) q → FGAb.inSupport (X i) q ∨ FGAb.inSupport (Z i) q) ∧
    (∀ i : Fin (n + 1), ∀ q, FGAb.inSupport (Z i) q →
      FGAb.inSupport (Y i) q ∨ ∃ h : 0 < i.val, FGAb.inSupport (X ⟨i.val - 1, by omega⟩) q)
  pi0 := fun X => X ⟨0, Nat.zero_lt_succ n⟩
  EM := fun A i => if i.val = 0 then A else FGAb.zero
  conn := fun k X => ∀ i : Fin (n + 1), i.val < k → FGAb.IsZero (X i)
  zero_isZero := fun _ => fgab_zero_isZero
  isZero_pi0 := fun X hX => hX ⟨0, Nat.zero_lt_succ n⟩
  unit_pi0 := rfl
  pi0_retract := fun X Y q hret hX => hret ⟨0, Nat.zero_lt_succ n⟩ q hX
  pi0_cofiber_surj := fun _ _ _ q hcof hZ => hcof.1 q hZ
  pi0_cofiber_ext := fun _ _ _ q hcof hY => hcof.2.1 ⟨0, Nat.zero_lt_succ n⟩ q hY
  pi0_tensor := fun X Y q => by
    rw [inSupport_modelTensorDeg]
    constructor
    · rintro ⟨i, hi, hX, hY⟩
      have hi0 : i = 0 := by dsimp only at hi; omega
      subst hi0; exact ⟨hX, hY⟩
    · rintro ⟨hX, hY⟩
      exact ⟨0, Nat.le_refl 0, hX, hY⟩
  pi0_oplus := fun X Y q => inSupport_directSum _ _ q
  pi0_EM := fun _ => rfl
  EM_zero := fun A hA i => by
    by_cases h : i.val = 0
    · simp only [h, ↓reduceIte]; exact hA
    · simp only [h, ↓reduceIte]; exact fgab_zero_isZero
  EM_exact_cofiber := fun A B C hex => by
    rcases hex with ⟨f, g, hinj, hsurj, hker⟩
    refine ⟨fun q hC => abHom_surj_inSupport g hsurj q hC, fun i q hB => ?_, fun i q hC => ?_⟩
    · by_cases h : i.val = 0
      · simp only [h, ↓reduceIte] at hB ⊢
        exact abGrp_exact_ext_inSupport ⟨f, g, hinj, hsurj, hker⟩ q hB
      · simp only [h, ↓reduceIte] at hB
        exact ((inSupport_iff_not_isZero_zero FGAb.zero).mp fgab_zero_isZero q hB).elim
    · by_cases h : i.val = 0
      · simp only [h, ↓reduceIte] at hC ⊢
        exact Or.inl (abHom_surj_inSupport g hsurj q hC)
      · simp only [h, ↓reduceIte] at hC
        exact ((inSupport_iff_not_isZero_zero FGAb.zero).mp fgab_zero_isZero q hC).elim
  EM_retract := fun A B ⟨i, r, hri⟩ k q hA => by
    by_cases h : k.val = 0
    · simp only [h, ↓reduceIte] at hA ⊢
      exact abHom_inj_inSupport i (fun x y hxy => by rw [← hri x, ← hri y, hxy]) q hA
    · simp only [h, ↓reduceIte] at hA
      exact ((inSupport_iff_not_isZero_zero FGAb.zero).mp fgab_zero_isZero q hA).elim
  EM_tensor := fun A B => by
    constructor
    · intro k q h
      rw [inSupport_modelTensorDeg]
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceIte] at h
        rcases (inSupport_tensor A B q).mp h with ⟨hA, hB⟩
        exact ⟨0, Nat.zero_le _, by simp [hA], by simp [hk, hB]⟩
      · simp only [hk, ↓reduceIte] at h
        exact ((inSupport_iff_not_isZero_zero FGAb.zero).mp fgab_zero_isZero q h).elim
    · intro k q h
      rw [inSupport_modelTensorDeg] at h
      rcases h with ⟨i, hi, hA, hB⟩
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceIte] at hB ⊢
          exact (inSupport_tensor A B q).mpr ⟨hA, hB⟩
        · simp only [Nat.sub_zero, hk0, ↓reduceIte] at hB
          exact ((inSupport_iff_not_isZero_zero FGAb.zero).mp fgab_zero_isZero q hB).elim
      · simp only [hi0, ↓reduceIte] at hA
        exact ((inSupport_iff_not_isZero_zero FGAb.zero).mp fgab_zero_isZero q hA).elim
  postnikov_zero := fun X => by
    refine ⟨fun i => if i.val = 0 then FGAb.zero else X i, fun i hi => ?_, ?_, ?_, ?_⟩
    · have hi0 : i.val = 0 := by omega
      simp only [hi0, ↓reduceIte]; exact fgab_zero_isZero
    · intro q h; exact h
    · intro i q hX
      by_cases hi0 : i.val = 0
      · exact Or.inr (by simp only [hi0, ↓reduceIte]; exact (by
          have heq : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0
          rw [← heq]; exact hX))
      · exact Or.inl (by simp only [hi0, ↓reduceIte]; exact hX)
    · intro i q hZ
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte] at hZ
        have heq : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0
        exact Or.inl (heq ▸ hZ)
      · simp only [hi0, ↓reduceIte] at hZ
        exact ((inSupport_iff_not_isZero_zero FGAb.zero).mp fgab_zero_isZero q hZ).elim
  conn_tensor := fun a b X Y hX hY k hk => by
    rw [inSupport_iff_not_isZero_zero]
    intro q hq
    rw [inSupport_modelTensorDeg] at hq
    rcases hq with ⟨i, hi, hXi, hYi⟩
    by_cases hia : i < a
    · exact (inSupport_iff_not_isZero_zero _).mp (hX ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩ hia) q hXi
    · have hkb : k.val - i < b := by omega
      exact (inSupport_iff_not_isZero_zero _).mp (hY ⟨k.val - i, by omega⟩ hkb) q hYi
  trunc_vanish := fun X hX i => hX i i.isLt

private lemma part4_concrete (n : Nat) :
    ∃ C : TruncSpectrumCat n,
      (∀ k : Nat, 1 ≤ k → k ≤ n + 1 → IsThickTensorIdeal C (fun X => C.conn k X)) ∧
      (∀ k : Nat, 1 ≤ k → k ≤ n →
        ∃ X : C.Obj, C.conn k X ∧ ¬ C.conn (k + 1) X) ∧
      (∀ k : Nat, 2 ≤ k → k ≤ n + 1 → ¬ IsRadical C (fun X => C.conn k X)) ∧
      (1 ≤ n → ∀ P : C.Obj → Prop, IsPrimeThickTensorIdeal C P → ¬ IsFiberClosed C P) := by
  refine ⟨concreteModel n, ?_, ?_, ?_, ?_⟩
  · intro k hk1 hkn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro X hX i _; exact hX i
    · intro X Y hret hY i hi
      rw [inSupport_iff_not_isZero_zero]
      intro q hq
      exact (inSupport_iff_not_isZero_zero _).mp (hY i hi) q (hret i q hq)
    · intro X Y Z hcof hX hZ i hi
      rw [inSupport_iff_not_isZero_zero]
      intro q hq
      rcases hcof.2.1 i q hq with h1 | h2
      · exact (inSupport_iff_not_isZero_zero _).mp (hX i hi) q h1
      · exact (inSupport_iff_not_isZero_zero _).mp (hZ i hi) q h2
    · intro X Y Z hcof hX hY i hi
      rw [inSupport_iff_not_isZero_zero]
      intro q hq
      rcases hcof.2.2 i q hq with h1 | ⟨hpos, h2⟩
      · exact (inSupport_iff_not_isZero_zero _).mp (hY i hi) q h1
      · exact (inSupport_iff_not_isZero_zero _).mp (hX ⟨i.val - 1, by omega⟩ (by dsimp only; omega)) q h2
    · intro X Y hX i hi
      have h0 : (concreteModel n).conn 0 Y := fun j hj => by omega
      have h := (concreteModel n).conn_tensor k 0 X Y hX h0
      exact h i (by omega)
    · intro X Y hY i hi
      have h0 : (concreteModel n).conn 0 X := fun j hj => by omega
      have h := (concreteModel n).conn_tensor 0 k X Y h0 hY
      exact h i (by omega)
  · intro k hk1 hkn
    let X : (concreteModel n).Obj := fun i => if i.val = k then FGAb.int else FGAb.zero
    refine ⟨X, fun i hi => ?_, fun h => ?_⟩
    · have hne : i.val ≠ k := by omega
      simp only [X, hne, ↓reduceIte]; exact fgab_zero_isZero
    · have hk0 := h ⟨k, by omega⟩ (by dsimp only; omega)
      simp only [X, ↓reduceIte, FGAb.IsZero, FGAb.int] at hk0
      omega
  · intro k hk2 hkn hRad
    have hn1 : 1 ≤ n := by omega
    let X : (concreteModel n).Obj := fun i => if i.val = 1 then FGAb.int else FGAb.zero
    have hX1 : (concreteModel n).conn 1 X := fun i hi => by
      have hne : i.val ≠ 1 := by omega
      simp only [X, hne, ↓reduceIte]; exact fgab_zero_isZero
    have hZ : (concreteModel n).IsZero (iterTensor (concreteModel n) (n + 1) X) :=
      part1_nilpotence n (concreteModel n) X hX1
    have hXk : (concreteModel n).conn k X :=
      hRad X (n + 1) (by omega) (fun i _ => hZ i)
    have h1 := hXk ⟨1, by omega⟩ (by dsimp only; omega)
    simp only [X, ↓reduceIte, FGAb.IsZero, FGAb.int] at h1
    omega
  · intro hn1 P hP hFib
    let Z : (concreteModel n).Obj := fun i => if i.val = 1 then FGAb.int else FGAb.zero
    have hZ1 : (concreteModel n).conn 1 Z := fun i hi => by
      have hne : i.val ≠ 1 := by omega
      simp only [Z, hne, ↓reduceIte]; exact fgab_zero_isZero
    have hPZ : P Z := (part1_radical n (concreteModel n) P hP.1 (prime_isRadical _ P hP)).1 Z hZ1
    have hP0 : P (concreteModel n).zero := hP.1.1 _ (concreteModel n).zero_isZero
    have hcof : (concreteModel n).IsCofiberSeq (concreteModel n).unit (concreteModel n).zero Z := by
      refine ⟨fun q h => ?_, fun i q h => ?_, fun i q h => ?_⟩
      · simp only [Z, show (0 : Nat) ≠ 1 by omega, ↓reduceIte] at h
        exact ((inSupport_iff_not_isZero_zero FGAb.zero).mp fgab_zero_isZero q h).elim
      · exact ((inSupport_iff_not_isZero_zero FGAb.zero).mp fgab_zero_isZero q h).elim
      · by_cases hi : i.val = 1
        · right
          refine ⟨by omega, ?_⟩
          simp only [concreteModel, hi, Nat.sub_self, ↓reduceIte]
          exact inSupport_int q
        · simp only [Z, hi, ↓reduceIte] at h
          exact ((inSupport_iff_not_isZero_zero FGAb.zero).mp fgab_zero_isZero q h).elim
    exact hP.2.1 (hFib _ _ _ hcof hP0 hPZ)

/-! ### Part 5: Non-Connective `[-n, n]` Obstruction -/

private lemma mem_finRangeInt (n : Nat) (i : Int) :
    i ∈ finRangeInt n ↔ -(n : Int) ≤ i ∧ i ≤ (n : Int) := by
  unfold finRangeInt
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(i + (n : Int)).toNat, ?_, ?_⟩
    · rw [List.mem_range]; omega
    · omega

private lemma part5_nonconn (n : Nat) (hn : 1 ≤ n) :
    let X := shiftNC n FGAb.int
    let Z := shiftNC (-(n : Int)) FGAb.int
    FGAb.IsZero ((tensorNC n (tensorNC n X X) Z) (n : Int)) ∧
    ¬ FGAb.IsZero ((tensorNC n X (tensorNC n X Z)) (n : Int)) := by
  dsimp only
  let X := shiftNC n FGAb.int
  let Z := shiftNC (-(n : Int)) FGAb.int
  have hXX_zero : ∀ k : Int, FGAb.IsZero (tensorNC n X X k) := by
    intro k
    unfold tensorNC
    split
    · rename_i hk
      rw [inSupport_iff_not_isZero_zero]
      intro q hq
      rw [inSupport_foldl_directSum] at hq
      rcases hq with h0 | ⟨i, hi, hti⟩
      · exact (inSupport_iff_not_isZero_zero FGAb.zero).mp fgab_zero_isZero q h0
      · rw [List.mem_filter, mem_finRangeInt] at hi
        rcases (inSupport_tensor (X i) (X (k - i)) q).mp hti with ⟨h1, h2⟩
        by_cases hi_eq : i = (n : Int)
        · have hne : k - i ≠ (n : Int) := by omega
          simp only [X, shiftNC, hne, ↓reduceIte] at h2
          exact (inSupport_iff_not_isZero_zero FGAb.zero).mp fgab_zero_isZero q h2
        · simp only [X, shiftNC, hi_eq, ↓reduceIte] at h1
          exact (inSupport_iff_not_isZero_zero FGAb.zero).mp fgab_zero_isZero q h1
    · exact fgab_zero_isZero
  constructor
  · unfold tensorNC
    split
    · rw [inSupport_iff_not_isZero_zero]
      intro q hq
      rw [inSupport_foldl_directSum] at hq
      rcases hq with h0 | ⟨i, _, hti⟩
      · exact (inSupport_iff_not_isZero_zero FGAb.zero).mp fgab_zero_isZero q h0
      · exact (inSupport_iff_not_isZero_zero _).mp (hXX_zero i) q ((inSupport_tensor _ _ q).mp hti).1
    · exact fgab_zero_isZero
  · intro hZ
    have hnot := (inSupport_iff_not_isZero_zero _).mp hZ SpecZ.zero
    apply hnot
    rw [tensorNC]
    have hnn : -(n : Int) ≤ (n : Int) ∧ (n : Int) ≤ (n : Int) := by omega
    rw [if_pos hnn]
    rw [inSupport_foldl_directSum]
    right
    refine ⟨(n : Int), ?_, ?_⟩
    · rw [List.mem_filter, mem_finRangeInt]
      exact ⟨by omega, by simp⟩
    · rw [inSupport_tensor]
      refine ⟨by simp [shiftNC, FGAb.inSupport, FGAb.int], ?_⟩
      have h0eq : (n : Int) - (n : Int) = 0 := by omega
      rw [h0eq, tensorNC]
      have h0b : -(n : Int) ≤ (0 : Int) ∧ (0 : Int) ≤ (n : Int) := by omega
      rw [if_pos h0b]
      rw [inSupport_foldl_directSum]
      right
      refine ⟨(n : Int), ?_, ?_⟩
      · rw [List.mem_filter, mem_finRangeInt]
        exact ⟨by omega, by simp⟩
      · rw [inSupport_tensor]
        exact ⟨by simp [shiftNC, FGAb.inSupport, FGAb.int],
          by simp [shiftNC, FGAb.inSupport, FGAb.int]⟩

end OMA.P_mo_266862

theorem OMA.solution : type_of% @OMA.S_mo_266862.main :=
  ⟨OMA.P_mo_266862.part1_nilpotence,
   OMA.P_mo_266862.part1_radical,
   fun _ C =>
     ⟨OMA.P_mo_266862.primeIdeal_isPrime C,
      OMA.P_mo_266862.primeIdeal_inj C,
      OMA.P_mo_266862.primeIdeal_surj C,
      OMA.P_mo_266862.primeIdeal_specializes C⟩,
   OMA.P_mo_266862.part4_concrete,
   OMA.P_mo_266862.part5_nonconn⟩
