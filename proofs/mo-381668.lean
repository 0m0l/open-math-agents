import OMAStatements.S_mo_381668

namespace OMA.P_mo_381668

open OMA.S_mo_381668

/-! ## Section 1. Finite Sums, Simplicial Identities, `IsOP5`/`IsOGRel`, and Plücker Homotopies -/

private lemma one_ne_zero_k {k : Type} [Field k] : (1 : k) ≠ 0 := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne k
  apply hxy
  calc x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [h]
    _ = 0 := mul_zero x
    _ = y * 0 := (mul_zero y).symm
    _ = y * 1 := by rw [h]
    _ = y := mul_one y

private lemma sub_zero_k {k : Type} [Field k] (a : k) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

private lemma add_left_comm_k {k : Type} [Field k] (a b c : k) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

private lemma fin4_cases_lem {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ r : Fin 4, P r
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private lemma fin6_cases_lem {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ a : Fin 6, P a
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5

private lemma fin4_cases_mk {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) :
    ∀ r : Fin 4, P r
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private lemma fin6_cases_mk {P : Fin 6 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩) :
    ∀ a : Fin 6, P a
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5

private lemma fin4_lit0 : (0 : Fin 4) = ⟨0, by decide⟩ := rfl
private lemma fin4_lit1 : (1 : Fin 4) = ⟨1, by decide⟩ := rfl
private lemma fin4_lit2 : (2 : Fin 4) = ⟨2, by decide⟩ := rfl
private lemma fin4_lit3 : (3 : Fin 4) = ⟨3, by decide⟩ := rfl

private lemma mul_left_comm_k {k : Type} [Field k] (a b c : k) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

private lemma sub_sub_cancel_k {k : Type} [Field k] (a b : k) : a - (a - b) = b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm b (-a), ← add_assoc, add_neg_cancel, zero_add]

private lemma inv_mul_cancel_k {k : Type} [Field k] {a : k} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel₀ ha]

private lemma mul_eq_zero_left_k {k : Type} [Field k] {a b : k} (h : a * b = 0) (hb : b ≠ 0) : a = 0 := by
  have h1 : (a * b) * b⁻¹ = 0 * b⁻¹ := congrArg (· * b⁻¹) h
  rw [mul_assoc, mul_inv_cancel₀ hb, mul_one, zero_mul] at h1
  exact h1

private lemma steinitz_abel_helper {k : Type} [Field k] (Zx Bz Wp Az B0 A0 U0 : k) :
    Zx + ((B0 + -Bz) + ((A0 + -Az) + -U0)) =
    (Zx + (-Bz + -Wp + -Az)) + ((A0 + (Wp + B0)) + -U0) := by
  rw [add_assoc Zx]
  congr 1
  have hl : (B0 + -Bz) + ((A0 + -Az) + -U0) = -Bz + (-Az + (A0 + (B0 + -U0))) := by
    rw [add_comm B0 (-Bz), add_assoc (-Bz), add_left_comm_k B0 (A0 + -Az),
        add_comm A0 (-Az), add_assoc (-Az)]
  have hr : (-Bz + -Wp + -Az) + ((A0 + (Wp + B0)) + -U0) = -Bz + (-Az + (A0 + (B0 + -U0))) := by
    rw [add_assoc (-Bz + -Wp), add_assoc (-Bz), add_left_comm_k (-Wp) (-Az),
        add_assoc A0 (Wp + B0), add_left_comm_k (-Wp) A0,
        add_assoc Wp B0 (-U0), ← add_assoc (-Wp) Wp, neg_add_cancel, zero_add]
  rw [hl, hr]

private lemma finSum_congr {k : Type} [Field k] {n : Nat} {f g : Fin n → k}
    (h : ∀ i, f i = g i) : finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, h 0]
    congr 1
    exact ih (fun i => h i.succ)

private lemma finSum_zero {k : Type} [Field k] (n : Nat) :
    finSum (fun _ : Fin n => (0 : k)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

private lemma finSum_add {k : Type} [Field k] {n : Nat} (f g : Fin n → k) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    calc f 0 + g 0 + (finSum (fun i => f i.succ) + finSum (fun i => g i.succ))
        = f 0 + (g 0 + (finSum (fun i => f i.succ) + finSum (fun i => g i.succ))) := add_assoc _ _ _
      _ = f 0 + (finSum (fun i => f i.succ) + (g 0 + finSum (fun i => g i.succ))) := by
          congr 1; rw [← add_assoc, add_comm (g 0), add_assoc]
      _ = (f 0 + finSum (fun i => f i.succ)) + (g 0 + finSum (fun i => g i.succ)) := (add_assoc _ _ _).symm

private lemma finSum_neg {k : Type} [Field k] {n : Nat} (f : Fin n → k) :
    finSum (fun i => -(f i)) = -(finSum f) := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    rw [← neg_add_rev, add_comm]

private lemma finSum_sub {k : Type} [Field k] {n : Nat} (f g : Fin n → k) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  simp only [sub_eq_add_neg, finSum_add, finSum_neg]

private lemma finSum_mul_left {k : Type} [Field k] {n : Nat} (c : k) (f : Fin n → k) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp [finSum, ih, mul_add]

private lemma finSum_mul_right {k : Type} [Field k] {n : Nat} (f : Fin n → k) (c : k) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp [finSum, ih, add_mul]

private lemma finSum_comm {k : Type} [Field k] {m n : Nat} (f : Fin m → Fin n → k) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ m ih => simp only [finSum, ih, finSum_add]

private lemma finSum_cast {k : Type} [Field k] {a b : Nat} (h : a = b) (f : Fin a → k) :
    finSum f = finSum (fun i : Fin b => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

private lemma finSum_split {k : Type} [Field k] {m n : Nat} (f : Fin (m + n) → k) :
    finSum f = finSum (fun i : Fin m => f ⟨i.val, by omega⟩) +
      finSum (fun j : Fin n => f ⟨m + j.val, by omega⟩) := by
  induction m with
  | zero =>
    simp only [finSum, zero_add]
    rw [finSum_cast (Nat.zero_add n)]
    exact finSum_congr (fun j => by congr 1; exact Fin.ext (by simp))
  | succ m ih =>
    have hsh : (m + 1) + n = (m + n) + 1 := by omega
    rw [finSum_cast hsh, finSum]
    have htail : finSum (fun i : Fin (m + n) => f ⟨i.succ.val, by omega⟩) =
        finSum (fun i : Fin (m + n) => f ⟨i.val + 1, by omega⟩) :=
      finSum_congr (fun i => by congr 1)
    rw [htail, ih (fun i => f ⟨i.val + 1, by omega⟩), finSum, ← add_assoc]
    exact congrArg₂ (· + ·)
      (congrArg (f ⟨0, by omega⟩ + ·) (finSum_congr (fun i => by congr 1)))
      (finSum_congr (fun j => by congr 1; exact Fin.ext (by dsimp; omega)))

private lemma altSum_congr {k : Type} [Field k] {m : Nat} {f g : Fin m → k}
    (h : ∀ i, f i = g i) : altSum f = altSum g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [altSum, h 0, ih (fun i => h i.succ)]

private lemma altSum_add {k : Type} [Field k] {m : Nat} (f g : Fin m → k) :
    altSum (fun i => f i + g i) = altSum f + altSum g := by
  induction m with
  | zero => simp [altSum]
  | succ m ih =>
    simp only [altSum, ih, sub_eq_add_neg, neg_add_rev]
    calc f 0 + g 0 + (-altSum (fun i => g i.succ) + -altSum (fun i => f i.succ))
        = f 0 + (g 0 + (-altSum (fun i => f i.succ) + -altSum (fun i => g i.succ))) := by
          rw [add_assoc, add_comm (-altSum (fun i => g i.succ))]
      _ = f 0 + (-altSum (fun i => f i.succ) + (g 0 + -altSum (fun i => g i.succ))) := by
          congr 1; rw [← add_assoc, add_comm (g 0), add_assoc]
      _ = (f 0 + -altSum (fun i => f i.succ)) + (g 0 + -altSum (fun i => g i.succ)) := (add_assoc _ _ _).symm

private lemma altSum_neg {k : Type} [Field k] {m : Nat} (f : Fin m → k) :
    altSum (fun i => -(f i)) = -(altSum f) := by
  induction m with
  | zero => simp [altSum]
  | succ m ih =>
    simp only [altSum, ih, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm]

private lemma altSum_sub {k : Type} [Field k] {m : Nat} (f g : Fin m → k) :
    altSum (fun i => f i - g i) = altSum f - altSum g := by
  simp only [sub_eq_add_neg, altSum_add, altSum_neg]

private lemma altSum_altSum_symm {k : Type} [Field k] :
    ∀ {m : Nat} (F : Fin (m + 1) → Fin m → k),
      (∀ (i : Fin m) (j : Fin (m + 1)), (hij : i.val < j.val) →
        F j i = F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val - 1, by have := j.isLt; omega⟩) →
      altSum (fun j : Fin (m + 1) => altSum (fun i : Fin m => F j i)) = 0
  | 0, _, _ => by simp [altSum]
  | m + 1, F, hsym => by
    have hsplit : ∀ (g : Fin (m + 2) → k), altSum g = g 0 - altSum (fun j : Fin (m + 1) => g j.succ) :=
      fun _ => rfl
    rw [hsplit]
    have hrow : altSum (fun j : Fin (m + 1) => altSum (fun i : Fin (m + 1) => F j.succ i)) =
        altSum (fun j : Fin (m + 1) => F j.succ 0) -
        altSum (fun j : Fin (m + 1) => altSum (fun i : Fin m => F j.succ i.succ)) := by
      have h1 : (fun j : Fin (m + 1) => altSum (fun i : Fin (m + 1) => F j.succ i)) =
          (fun j : Fin (m + 1) => F j.succ 0 - altSum (fun i : Fin m => F j.succ i.succ)) := rfl
      rw [h1, altSum_sub]
    rw [hrow]
    have hsub0 : altSum (fun j : Fin (m + 1) => altSum (fun i : Fin m => F j.succ i.succ)) = 0 := by
      apply altSum_altSum_symm (fun j i => F j.succ i.succ)
      intro i j hij
      have h := hsym ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (by dsimp; omega)
      have h0 : (⟨j.val + 1, by omega⟩ : Fin (m + 2)) = j.succ := rfl
      have h1 : (⟨(⟨i.val + 1, by omega⟩ : Fin (m + 1)).val, by omega⟩ : Fin (m + 1)) = i.succ := rfl
      have h2 : (⟨(⟨i.val + 1, by omega⟩ : Fin (m + 1)).val, by omega⟩ : Fin (m + 2)) =
          (⟨i.val, by omega⟩ : Fin (m + 1)).succ := rfl
      have h3 : (⟨(⟨j.val + 1, by omega⟩ : Fin (m + 2)).val - 1, by omega⟩ : Fin (m + 1)) =
          (⟨j.val - 1, by omega⟩ : Fin m).succ := Fin.ext (by dsimp; omega)
      simpa only [h0, h1, h2, h3] using h
    rw [hsub0, sub_zero_k]
    have hdiag : altSum (fun j : Fin (m + 1) => F j.succ 0) = altSum (fun i : Fin (m + 1) => F 0 i) := by
      refine altSum_congr (fun j => ?_)
      have h := hsym ⟨0, Nat.zero_lt_succ m⟩ j.succ (Nat.zero_lt_succ j.val)
      have h1 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
      have h2 : (⟨0, by omega⟩ : Fin (m + 2)) = 0 := rfl
      have h3 : (⟨j.succ.val - 1, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by simp)
      simpa only [h1, h2, h3] using h
    rw [hdiag, sub_self]

private lemma simplex_ext {q : Nat} {s₁ s₂ : Simplex q} (h : s₁.verts = s₂.verts) : s₁ = s₂ := by
  cases s₁; cases s₂; cases h; rfl

private lemma simplex_face_face {q : Nat} (s : Simplex (q + 2))
    (i : Fin (q + 2)) (j : Fin (q + 3)) (hij : i.val < j.val) :
    (s.face j).face i = (s.face ⟨i.val, by omega⟩).face ⟨j.val - 1, by omega⟩ := by
  apply simplex_ext
  funext t
  simp only [Simplex.face]
  congr 1
  by_cases hti : t.val < i.val
  · have htj : t.val < j.val := by omega
    have htj1 : t.val < j.val - 1 := by omega
    simp only [hti, htj, htj1, ↓reduceIte]
  · simp only [hti, ↓reduceIte]
    by_cases htj1 : t.val < j.val - 1
    · have htsj : t.val + 1 < j.val := by omega
      have hti' : ¬ (t.val < i.val) := hti
      simp only [htj1, htsj, hti', ↓reduceIte]
    · have htsj : ¬ (t.val + 1 < j.val) := by omega
      have htsi : ¬ (t.val + 1 < i.val) := by omega
      simp only [htj1, htsj, htsi, ↓reduceIte]

private lemma cechDiff1_cechDiff1 {k : Type} [Field k] {q : Nat}
    (c : Simplex q → Exp6 → k) (s : Simplex (q + 2)) (α : Exp6) :
    cechDiff1 (cechDiff1 c) s α = 0 := by
  simp only [cechDiff1]
  apply altSum_altSum_symm
  intro i j hij
  rw [simplex_face_face s i j hij]

private lemma cechDiff4_cechDiff4 {k : Type} [Field k] {q : Nat}
    (c : Simplex q → Fin 4 → Exp6 → k) (s : Simplex (q + 2)) (r : Fin 4) (α : Exp6) :
    cechDiff4 (cechDiff4 c) s r α = 0 := by
  simp only [cechDiff4]
  apply altSum_altSum_symm
  intro i j hij
  rw [simplex_face_face s i j hij]

private lemma simplex_verts_ge_idx {q : Nat} (s : Simplex q) :
    ∀ i : Fin (q + 1), i.val ≤ (s.verts i).val := by
  intro ⟨iv, hiv⟩
  induction iv with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := s.strictMono ⟨n, by omega⟩ ⟨n + 1, hiv⟩ (by dsimp; omega)
    dsimp only at h1 h2 ⊢
    omega

private lemma simplex_ge_six_empty {q : Nat} (hq : 6 ≤ q) (s : Simplex q) : False := by
  have h := simplex_verts_ge_idx s ⟨6, by omega⟩
  have hlt := (s.verts ⟨6, by omega⟩).isLt
  dsimp only at h
  omega

/-! ### `IsOP5`, `mulP`, `mulPInv`, `mulQ`, and `IsOGRel` closure lemmas -/

private lemma isOP5_zero {k : Type} [Field k] (d : Int) {q : Nat} (s : Simplex q) :
    IsOP5 k d s (fun _ => 0) :=
  ⟨⟨[], fun _ h => False.elim (h rfl)⟩, fun _ h => False.elim (h rfl), fun _ h => False.elim (h rfl)⟩

private lemma isOP5_add {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    {f g : Exp6 → k} (hf : IsOP5 k d s f) (hg : IsOP5 k d s g) :
    IsOP5 k d s (fun α => f α + g α) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Lf, hLf⟩ := hf.1
    obtain ⟨Lg, hLg⟩ := hg.1
    refine ⟨Lf ++ Lg, fun α hα => ?_⟩
    by_cases h : f α = 0
    · dsimp only at hα; rw [h, zero_add] at hα; exact List.mem_append_right Lf (hLg α hα)
    · exact List.mem_append_left Lg (hLf α h)
  · intro α hα
    by_cases h : f α = 0
    · dsimp only at hα; rw [h, zero_add] at hα; exact hg.2.1 α hα
    · exact hf.2.1 α h
  · intro α hα a ha
    by_cases h : f α = 0
    · dsimp only at hα; rw [h, zero_add] at hα; exact hg.2.2 α hα a ha
    · exact hf.2.2 α h a ha

private lemma isOP5_neg {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    {f : Exp6 → k} (hf : IsOP5 k d s f) :
    IsOP5 k d s (fun α => -(f α)) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Lf, hLf⟩ := hf.1
    exact ⟨Lf, fun α hα => hLf α (fun h => hα (by dsimp only; rw [h, neg_zero]))⟩
  · exact fun α hα => hf.2.1 α (fun h => hα (by dsimp only; rw [h, neg_zero]))
  · exact fun α hα => hf.2.2 α (fun h => hα (by dsimp only; rw [h, neg_zero]))

private lemma isOP5_sub {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    {f g : Exp6 → k} (hf : IsOP5 k d s f) (hg : IsOP5 k d s g) :
    IsOP5 k d s (fun α => f α - g α) := by
  have h := isOP5_add hf (isOP5_neg hg)
  simpa only [sub_eq_add_neg] using h

private lemma isOP5_smul {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    (c : k) {f : Exp6 → k} (hf : IsOP5 k d s f) :
    IsOP5 k d s (fun α => c * f α) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Lf, hLf⟩ := hf.1
    exact ⟨Lf, fun α hα => hLf α (fun h => hα (by dsimp only; rw [h, mul_zero]))⟩
  · exact fun α hα => hf.2.1 α (fun h => hα (by dsimp only; rw [h, mul_zero]))
  · exact fun α hα => hf.2.2 α (fun h => hα (by dsimp only; rw [h, mul_zero]))

private lemma isOP5_finSum {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} :
    ∀ {n : Nat} {F : Fin n → Exp6 → k}, (∀ j, IsOP5 k d s (F j)) →
      IsOP5 k d s (fun α => finSum (fun j => F j α))
  | 0, _, _ => isOP5_zero d s
  | _ + 1, _, hF => isOP5_add (hF 0) (isOP5_finSum (fun j => hF j.succ))

private lemma isOP5_altSum {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} :
    ∀ {n : Nat} {F : Fin n → Exp6 → k}, (∀ j, IsOP5 k d s (F j)) →
      IsOP5 k d s (fun α => altSum (fun j => F j α))
  | 0, _, _ => isOP5_zero d s
  | _ + 1, _, hF => isOP5_sub (hF 0) (isOP5_altSum (fun j => hF j.succ))

private lemma isOP5_face_res {k : Type} [Field k] {d : Int} {q : Nat}
    (s : Simplex (q + 1)) (j : Fin (q + 2)) {f : Exp6 → k} (hf : IsOP5 k d (s.face j) f) :
    IsOP5 k d s f := by
  refine ⟨hf.1, hf.2.1, fun α hα a ha => ?_⟩
  obtain ⟨i, hi⟩ := hf.2.2 α hα a ha
  exact ⟨if i.val < j.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩, hi⟩

private lemma isOP5_linComb {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} :
    ∀ {m : Nat} (a : Fin m → k) {f : Fin m → Exp6 → k},
      (∀ j, IsOP5 k d s (f j)) → IsOP5 k d s (fun α => finSum (fun j => a j * f j α))
  | 0, _, _, _ => isOP5_zero d s
  | _ + 1, a, _, hf =>
      isOP5_add (isOP5_smul (a 0) (hf 0)) (isOP5_linComb (fun j => a j.succ) (fun j => hf j.succ))

private lemma isOP5_mulP {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    (a : Fin 6) {f : Exp6 → k} (hf : IsOP5 k d s f) :
    IsOP5 k (d + 1) s (mulP a f) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Lf, hLf⟩ := hf.1
    refine ⟨Lf.map (fun β i => β i + if i = a then 1 else 0), fun α hα => ?_⟩
    refine List.mem_map.mpr ⟨expShift1 a α, hLf (expShift1 a α) hα, funext (fun i => ?_)⟩
    simp only [expShift1]; omega
  · intro α hα
    have hdeg := hf.2.1 (expShift1 a α) hα
    simp only [expDeg, expShift1] at hdeg ⊢
    revert a hdeg; refine fin6_cases_lem ?_ ?_ ?_ ?_ ?_ ?_ <;> (intro hdeg; simp at hdeg ⊢; omega)
  · intro α hα b hb
    apply hf.2.2 (expShift1 a α) hα b
    simp only [expShift1]
    by_cases hba : b = a
    · rw [if_pos hba]; omega
    · rw [if_neg hba]; omega

private def expUnshift1 (a : Fin 6) (α : Exp6) : Exp6 :=
  fun i => α i + (if i = a then 1 else 0)

private def mulPInv {k : Type} [Field k] (a : Fin 6) (f : Exp6 → k) : Exp6 → k :=
  fun α => f (expUnshift1 a α)

private lemma mulP_mulPInv {k : Type} [Field k] (a : Fin 6) (f : Exp6 → k) (α : Exp6) :
    mulP a (mulPInv a f) α = f α := by
  simp only [mulP, mulPInv]
  congr 1; funext i; simp only [expShift1, expUnshift1]; omega

private lemma mulPInv_mulP {k : Type} [Field k] (a : Fin 6) (f : Exp6 → k) (α : Exp6) :
    mulPInv a (mulP a f) α = f α := by
  simp only [mulP, mulPInv]
  congr 1; funext i; simp only [expShift1, expUnshift1]; omega

private lemma mulP_mulPInv_comm {k : Type} [Field k] (a b : Fin 6) (f : Exp6 → k) (α : Exp6) :
    mulP a (mulPInv b f) α = mulPInv b (mulP a f) α := by
  simp only [mulP, mulPInv]; congr 1; funext i; simp only [expShift1, expUnshift1]; omega

private lemma isOP5_mulPInv {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    (a : Fin 6) (ha : s.hasVert a) {f : Exp6 → k} (hf : IsOP5 k d s f) :
    IsOP5 k (d - 1) s (mulPInv a f) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Lf, hLf⟩ := hf.1
    refine ⟨Lf.map (fun β i => β i - if i = a then 1 else 0), fun α hα => ?_⟩
    refine List.mem_map.mpr ⟨expUnshift1 a α, hLf (expUnshift1 a α) hα, funext (fun i => ?_)⟩
    simp only [expUnshift1]; omega
  · intro α hα
    have hdeg := hf.2.1 (expUnshift1 a α) hα
    simp only [expDeg, expUnshift1] at hdeg ⊢
    revert a hdeg; refine fin6_cases_lem ?_ ?_ ?_ ?_ ?_ ?_ <;> (intro hdeg; simp at hdeg ⊢; omega)
  · intro α hα b hb
    by_cases hba : b = a
    · subst hba; exact ha
    · apply hf.2.2 (expUnshift1 a α) hα b
      simp only [expUnshift1, if_neg hba, Int.add_zero]
      exact hb

private lemma isOP5_mulQ {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    {h : Exp6 → k} (hh : IsOP5 k (d - 2) s h) :
    IsOP5 k d s (mulQ h) := by
  have hstep : ∀ (a b : Fin 6), IsOP5 k d s (fun α => h (expShift a b α)) := by
    intro a b
    have h1 := isOP5_mulP a (isOP5_mulP b hh)
    have hdeg : (d - 2) + 1 + 1 = d := by omega
    rw [hdeg] at h1
    have heq : mulP a (mulP b h) = (fun α => h (expShift a b α)) := by
      funext α; simp only [mulP]; congr 1
    rw [heq] at h1
    exact h1
  exact isOP5_add (isOP5_sub (hstep 0 5) (hstep 1 4)) (hstep 2 3)

private lemma mulQ_add {k : Type} [Field k] (h₁ h₂ : Exp6 → k) (α : Exp6) :
    mulQ (fun β => h₁ β + h₂ β) α = mulQ h₁ α + mulQ h₂ α := by
  simp only [mulQ, sub_eq_add_neg, neg_add_rev]
  calc (h₁ (expShift 0 5 α) + h₂ (expShift 0 5 α)) +
        (-h₂ (expShift 1 4 α) + -h₁ (expShift 1 4 α)) +
        (h₁ (expShift 2 3 α) + h₂ (expShift 2 3 α))
      = ((h₁ (expShift 0 5 α) + -h₁ (expShift 1 4 α)) +
         (h₂ (expShift 0 5 α) + -h₂ (expShift 1 4 α))) +
        (h₁ (expShift 2 3 α) + h₂ (expShift 2 3 α)) := by
          congr 1
          rw [add_comm (-h₂ (expShift 1 4 α)), add_assoc, ← add_assoc (h₂ (expShift 0 5 α)),
              add_comm (h₂ (expShift 0 5 α)), add_assoc, ← add_assoc]
    _ = ((h₁ (expShift 0 5 α) + -h₁ (expShift 1 4 α)) + h₁ (expShift 2 3 α)) +
        ((h₂ (expShift 0 5 α) + -h₂ (expShift 1 4 α)) + h₂ (expShift 2 3 α)) := by
          rw [add_assoc (h₁ (expShift 0 5 α) + -h₁ (expShift 1 4 α)),
              ← add_assoc (h₂ (expShift 0 5 α) + -h₂ (expShift 1 4 α)),
              add_comm (h₂ (expShift 0 5 α) + -h₂ (expShift 1 4 α)),
              add_assoc (h₁ (expShift 2 3 α)), ← add_assoc]

private lemma mulQ_neg {k : Type} [Field k] (h : Exp6 → k) (α : Exp6) :
    mulQ (fun β => -(h β)) α = -(mulQ h α) := by
  simp only [mulQ, sub_eq_add_neg, neg_add_rev, neg_neg]
  rw [add_comm (-h (expShift 2 3 α)), add_comm (h (expShift 1 4 α))]

private lemma mulQ_sub {k : Type} [Field k] (h₁ h₂ : Exp6 → k) (α : Exp6) :
    mulQ (fun β => h₁ β - h₂ β) α = mulQ h₁ α - mulQ h₂ α := by
  simp only [sub_eq_add_neg, mulQ_add, mulQ_neg]

private lemma mulQ_smul {k : Type} [Field k] (c : k) (h : Exp6 → k) (α : Exp6) :
    mulQ (fun β => c * h β) α = c * mulQ h α := by
  simp only [mulQ, mul_add, mul_sub]

private lemma mulQ_mulP {k : Type} [Field k] (a : Fin 6) (h : Exp6 → k) (α : Exp6) :
    mulQ (mulP a h) α = mulP a (mulQ h) α := by
  simp only [mulQ, mulP]
  have hc : ∀ (x y : Fin 6), expShift1 a (expShift x y α) = expShift x y (expShift1 a α) := by
    intro x y; funext i; simp only [expShift1, expShift]; omega
  rw [hc 0 5, hc 1 4, hc 2 3]

private lemma mulQ_mulPInv {k : Type} [Field k] (a : Fin 6) (h : Exp6 → k) (α : Exp6) :
    mulQ (mulPInv a h) α = mulPInv a (mulQ h) α := by
  simp only [mulQ, mulPInv]
  have hc : ∀ (x y : Fin 6), expUnshift1 a (expShift x y α) = expShift x y (expUnshift1 a α) := by
    intro x y; funext i; simp only [expUnshift1, expShift]; omega
  rw [hc 0 5, hc 1 4, hc 2 3]

private lemma mulQ_finSum {k : Type} [Field k] :
    ∀ {n : Nat} (H : Fin n → Exp6 → k) (α : Exp6),
      mulQ (fun β => finSum (fun j => H j β)) α = finSum (fun j => mulQ (H j) α)
  | 0, _, _ => by simp [mulQ, finSum]
  | _ + 1, H, α => by simp only [finSum, mulQ_add, mulQ_finSum (fun j => H j.succ) α]

private lemma mulQ_altSum {k : Type} [Field k] :
    ∀ {n : Nat} (H : Fin n → Exp6 → k) (α : Exp6),
      mulQ (fun β => altSum (fun j => H j β)) α = altSum (fun j => mulQ (H j) α)
  | 0, _, _ => by simp [mulQ, altSum]
  | _ + 1, H, α => by simp only [altSum, mulQ_sub, mulQ_altSum (fun j => H j.succ) α]

private lemma isOGRel_refl {k : Type} [Field k] (d : Int) {q : Nat} (s : Simplex q) (f : Exp6 → k) :
    IsOGRel k d s f f :=
  ⟨fun _ => 0, isOP5_zero (d - 2) s, fun α => by simp [mulQ]⟩

private lemma isOGRel_symm {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    {f g : Exp6 → k} (h : IsOGRel k d s f g) : IsOGRel k d s g f := by
  obtain ⟨u, hu, heq⟩ := h
  refine ⟨fun β => -(u β), isOP5_neg hu, fun α => ?_⟩
  rw [mulQ_neg, ← heq α, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg]

private lemma isOGRel_trans {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    {f g h : Exp6 → k} (h₁ : IsOGRel k d s f g) (h₂ : IsOGRel k d s g h) :
    IsOGRel k d s f h := by
  obtain ⟨u₁, hu₁, heq₁⟩ := h₁
  obtain ⟨u₂, hu₂, heq₂⟩ := h₂
  refine ⟨fun β => u₁ β + u₂ β, isOP5_add hu₁ hu₂, fun α => ?_⟩
  rw [mulQ_add, ← heq₁ α, ← heq₂ α]
  simp only [sub_eq_add_neg, add_assoc]
  rw [← add_assoc (-(g α)), neg_add_cancel, zero_add]

private lemma isOGRel_add {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    {f₁ f₂ g₁ g₂ : Exp6 → k} (h₁ : IsOGRel k d s f₁ g₁) (h₂ : IsOGRel k d s f₂ g₂) :
    IsOGRel k d s (fun α => f₁ α + f₂ α) (fun α => g₁ α + g₂ α) := by
  obtain ⟨u₁, hu₁, heq₁⟩ := h₁
  obtain ⟨u₂, hu₂, heq₂⟩ := h₂
  refine ⟨fun β => u₁ β + u₂ β, isOP5_add hu₁ hu₂, fun α => ?_⟩
  rw [mulQ_add, ← heq₁ α, ← heq₂ α]
  simp only [sub_eq_add_neg, neg_add_rev]
  calc f₁ α + f₂ α + (-g₂ α + -g₁ α)
      = f₁ α + (f₂ α + (-g₁ α + -g₂ α)) := by rw [add_assoc, add_comm (-g₂ α)]
    _ = f₁ α + (-g₁ α + (f₂ α + -g₂ α)) := by congr 1; rw [← add_assoc, add_comm (f₂ α), add_assoc]
    _ = (f₁ α + -g₁ α) + (f₂ α + -g₂ α) := (add_assoc _ _ _).symm

private lemma isOGRel_neg {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    {f g : Exp6 → k} (h : IsOGRel k d s f g) :
    IsOGRel k d s (fun α => -(f α)) (fun α => -(g α)) := by
  obtain ⟨u, hu, heq⟩ := h
  refine ⟨fun β => -(u β), isOP5_neg hu, fun α => ?_⟩
  rw [mulQ_neg, ← heq α, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, add_comm]

private lemma isOGRel_sub {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    {f₁ f₂ g₁ g₂ : Exp6 → k} (h₁ : IsOGRel k d s f₁ g₁) (h₂ : IsOGRel k d s f₂ g₂) :
    IsOGRel k d s (fun α => f₁ α - f₂ α) (fun α => g₁ α - g₂ α) := by
  have h := isOGRel_add h₁ (isOGRel_neg h₂)
  simpa only [sub_eq_add_neg] using h

private lemma isOGRel_smul {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    (c : k) {f g : Exp6 → k} (h : IsOGRel k d s f g) :
    IsOGRel k d s (fun α => c * f α) (fun α => c * g α) := by
  obtain ⟨u, hu, heq⟩ := h
  refine ⟨fun β => c * u β, isOP5_smul c hu, fun α => ?_⟩
  rw [mulQ_smul, ← heq α, mul_sub]

private lemma isOGRel_mulP {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    (a : Fin 6) {f g : Exp6 → k} (h : IsOGRel k d s f g) :
    IsOGRel k (d + 1) s (mulP a f) (mulP a g) := by
  obtain ⟨u, hu, heq⟩ := h
  have hu' : IsOP5 k (d + 1 - 2) s (mulP a u) := by
    have hdeg : d - 2 + 1 = d + 1 - 2 := by omega
    rw [← hdeg]; exact isOP5_mulP a hu
  refine ⟨mulP a u, hu', fun α => ?_⟩
  rw [mulQ_mulP]
  exact heq (expShift1 a α)

private lemma isOGRel_mulPInv {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    (a : Fin 6) (ha : s.hasVert a) {f g : Exp6 → k} (h : IsOGRel k d s f g) :
    IsOGRel k (d - 1) s (mulPInv a f) (mulPInv a g) := by
  obtain ⟨u, hu, heq⟩ := h
  have hu' : IsOP5 k (d - 1 - 2) s (mulPInv a u) := by
    have hdeg : d - 2 - 1 = d - 1 - 2 := by omega
    rw [← hdeg]; exact isOP5_mulPInv a ha hu
  refine ⟨mulPInv a u, hu', fun α => ?_⟩
  rw [mulQ_mulPInv]
  exact heq (expUnshift1 a α)

private lemma isOGRel_finSum {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} :
    ∀ {n : Nat} {F G : Fin n → Exp6 → k},
      (∀ j, IsOGRel k d s (F j) (G j)) →
      IsOGRel k d s (fun α => finSum (fun j => F j α)) (fun α => finSum (fun j => G j α))
  | 0, _, _, _ => isOGRel_refl d s _
  | _ + 1, _, _, h => isOGRel_add (h 0) (isOGRel_finSum (fun j => h j.succ))

private lemma isOGRel_altSum {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q} :
    ∀ {n : Nat} {F G : Fin n → Exp6 → k},
      (∀ j, IsOGRel k d s (F j) (G j)) →
      IsOGRel k d s (fun α => altSum (fun j => F j α)) (fun α => altSum (fun j => G j α))
  | 0, _, _, _ => isOGRel_refl d s _
  | _ + 1, _, _, h => isOGRel_sub (h 0) (isOGRel_altSum (fun j => h j.succ))

private lemma isOGRel_face_res {k : Type} [Field k] {d : Int} {q : Nat}
    (s : Simplex (q + 1)) (j : Fin (q + 2)) {f g : Exp6 → k}
    (h : IsOGRel k d (s.face j) f g) : IsOGRel k d s f g := by
  obtain ⟨u, hu, heq⟩ := h
  exact ⟨u, isOP5_face_res s j hu, heq⟩

private lemma isOGRel_cechDiff4 {k : Type} [Field k] {d : Int} {q : Nat}
    {c₁ c₂ : Simplex q → Fin 4 → Exp6 → k}
    (h : ∀ s r, IsOGRel k d s (c₁ s r) (c₂ s r)) (s : Simplex (q + 1)) (r : Fin 4) :
    IsOGRel k d s (cechDiff4 c₁ s r) (cechDiff4 c₂ s r) :=
  isOGRel_altSum (fun j => isOGRel_face_res s j (h (s.face j) r))

/-! ### Plücker Matrix Identities and Explicit Chart Homotopies `matK`, `matKtilde` -/

private lemma mulP_mulP_eq_shift {k : Type} [Field k] (a b : Fin 6) (f : Exp6 → k) (α : Exp6) :
    mulP a (mulP b f) α = f (expShift a b α) := by
  simp only [mulP]; congr 1

private lemma abel_add3 {k : Type} [Field k] (a₁ a₂ a₃ b₁ b₂ b₃ : k) :
    (a₁ + b₁) + (a₂ + b₂) + (a₃ + b₃) = (a₁ + a₂ + a₃) + (b₁ + b₂ + b₃) := by
  rw [add_assoc a₁, ← add_assoc b₁, add_comm b₁ a₂, add_assoc a₂, ← add_assoc a₁,
      add_assoc (a₁ + a₂), ← add_assoc (b₁ + b₂), add_comm (b₁ + b₂) a₃, add_assoc a₃, ← add_assoc]

private lemma matM_add {k : Type} [Field k] (u v : Fin 4 → Exp6 → k) (r : Fin 4) (α : Exp6) :
    matM (fun i β => u i β + v i β) r α = matM u r α + matM v r α := by
  revert r; refine fin4_cases_lem ?_ ?_ ?_ ?_ <;> simp only [matM, mulP, sub_eq_add_neg, neg_add_rev]
  · exact abel_add3 _ _ _ _ _ _
  · rw [add_comm (-v 0 _)]; exact abel_add3 _ _ _ _ _ _
  · rw [add_comm (-v 0 _), add_comm (-v 1 _)]; exact abel_add3 _ _ _ _ _ _
  · rw [add_comm (-v 0 _), add_comm (-v 1 _), add_comm (-v 2 _)]; exact abel_add3 _ _ _ _ _ _

private lemma matM_neg {k : Type} [Field k] (u : Fin 4 → Exp6 → k) (r : Fin 4) (α : Exp6) :
    matM (fun i β => -(u i β)) r α = -(matM u r α) := by
  revert r; refine fin4_cases_lem ?_ ?_ ?_ ?_ <;> simp only [matM, mulP, sub_eq_add_neg, neg_add_rev, neg_neg]
  · rw [add_comm (-(u 3 _)), add_comm (-(u 2 _))]
  · rw [add_comm (-(u 3 _)), add_comm (-(u 2 _))]
  · rw [add_comm (-(u 3 _)), add_comm (u 1 _)]
  · rw [add_comm (u 2 _), add_comm (u 1 _)]

private lemma matM_sub {k : Type} [Field k] (u v : Fin 4 → Exp6 → k) (r : Fin 4) (α : Exp6) :
    matM (fun i β => u i β - v i β) r α = matM u r α - matM v r α := by
  simp only [sub_eq_add_neg, matM_add, matM_neg]

private lemma matM_smul {k : Type} [Field k] (c : k) (u : Fin 4 → Exp6 → k) (r : Fin 4) (α : Exp6) :
    matM (fun i β => c * u i β) r α = c * matM u r α := by
  revert r; refine fin4_cases_lem ?_ ?_ ?_ ?_ <;> simp only [matM, mulP, mul_add, mul_sub, mul_neg]

private lemma matMtilde_add {k : Type} [Field k] (u v : Fin 4 → Exp6 → k) (r : Fin 4) (α : Exp6) :
    matMtilde (fun i β => u i β + v i β) r α = matMtilde u r α + matMtilde v r α := by
  revert r; refine fin4_cases_lem ?_ ?_ ?_ ?_ <;> simp only [matMtilde, mulP, sub_eq_add_neg, neg_add_rev]
  · rw [add_comm (-v 2 _)]; exact abel_add3 _ _ _ _ _ _
  · rw [add_comm (-v 0 _), add_comm (-v 3 _)]; exact abel_add3 _ _ _ _ _ _
  · rw [add_comm (-v 1 _)]; exact abel_add3 _ _ _ _ _ _
  · rw [add_comm (-v 0 _), add_comm (-v 2 _)]; exact abel_add3 _ _ _ _ _ _

private lemma matMtilde_neg {k : Type} [Field k] (u : Fin 4 → Exp6 → k) (r : Fin 4) (α : Exp6) :
    matMtilde (fun i β => -(u i β)) r α = -(matMtilde u r α) := by
  revert r; refine fin4_cases_lem ?_ ?_ ?_ ?_ <;> simp only [matMtilde, mulP, sub_eq_add_neg, neg_add_rev, neg_neg]
  · rw [add_comm (-(u 3 _)), add_comm (u 2 _)]
  · rw [add_comm (u 3 _), add_comm (-(u 2 _))]
  · rw [add_comm (-(u 3 _)), add_comm (u 1 _)]
  · rw [add_comm (u 2 _), add_comm (-(u 1 _))]

private lemma matMtilde_sub {k : Type} [Field k] (u v : Fin 4 → Exp6 → k) (r : Fin 4) (α : Exp6) :
    matMtilde (fun i β => u i β - v i β) r α = matMtilde u r α - matMtilde v r α := by
  simp only [sub_eq_add_neg, matMtilde_add, matMtilde_neg]

private lemma matMtilde_smul {k : Type} [Field k] (c : k) (u : Fin 4 → Exp6 → k) (r : Fin 4) (α : Exp6) :
    matMtilde (fun i β => c * u i β) r α = c * matMtilde u r α := by
  revert r; refine fin4_cases_lem ?_ ?_ ?_ ?_ <;> simp only [matMtilde, mulP, mul_add, mul_sub, mul_neg]

private lemma isOP5_matM {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    {v : Fin 4 → Exp6 → k} (hv : ∀ r, IsOP5 k d s (v r)) (r : Fin 4) :
    IsOP5 k (d + 1) s (matM v r) := by
  revert r; refine fin4_cases_lem ?_ ?_ ?_ ?_
  · exact isOP5_add (isOP5_add (isOP5_mulP 0 (hv 1)) (isOP5_mulP 1 (hv 2))) (isOP5_mulP 2 (hv 3))
  · exact isOP5_add (isOP5_add (isOP5_neg (isOP5_mulP 0 (hv 0))) (isOP5_mulP 3 (hv 2))) (isOP5_mulP 4 (hv 3))
  · exact isOP5_add (isOP5_sub (isOP5_neg (isOP5_mulP 1 (hv 0))) (isOP5_mulP 3 (hv 1))) (isOP5_mulP 5 (hv 3))
  · exact isOP5_sub (isOP5_sub (isOP5_neg (isOP5_mulP 2 (hv 0))) (isOP5_mulP 4 (hv 1))) (isOP5_mulP 5 (hv 2))

private lemma isOP5_matMtilde {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    {v : Fin 4 → Exp6 → k} (hv : ∀ r, IsOP5 k d s (v r)) (r : Fin 4) :
    IsOP5 k (d + 1) s (matMtilde v r) := by
  revert r; refine fin4_cases_lem ?_ ?_ ?_ ?_
  · exact isOP5_add (isOP5_sub (isOP5_mulP 5 (hv 1)) (isOP5_mulP 4 (hv 2))) (isOP5_mulP 3 (hv 3))
  · exact isOP5_sub (isOP5_add (isOP5_neg (isOP5_mulP 5 (hv 0))) (isOP5_mulP 2 (hv 2))) (isOP5_mulP 1 (hv 3))
  · exact isOP5_add (isOP5_sub (isOP5_mulP 4 (hv 0)) (isOP5_mulP 2 (hv 1))) (isOP5_mulP 0 (hv 3))
  · exact isOP5_sub (isOP5_add (isOP5_neg (isOP5_mulP 3 (hv 0))) (isOP5_mulP 1 (hv 1))) (isOP5_mulP 0 (hv 2))

private lemma isOGRel_matM {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    {u v : Fin 4 → Exp6 → k} (h : ∀ r, IsOGRel k d s (u r) (v r)) (r : Fin 4) :
    IsOGRel k (d + 1) s (matM u r) (matM v r) := by
  revert r; refine fin4_cases_lem ?_ ?_ ?_ ?_
  · exact isOGRel_add (isOGRel_add (isOGRel_mulP 0 (h 1)) (isOGRel_mulP 1 (h 2))) (isOGRel_mulP 2 (h 3))
  · exact isOGRel_add (isOGRel_add (isOGRel_neg (isOGRel_mulP 0 (h 0))) (isOGRel_mulP 3 (h 2))) (isOGRel_mulP 4 (h 3))
  · exact isOGRel_add (isOGRel_sub (isOGRel_neg (isOGRel_mulP 1 (h 0))) (isOGRel_mulP 3 (h 1))) (isOGRel_mulP 5 (h 3))
  · exact isOGRel_sub (isOGRel_sub (isOGRel_neg (isOGRel_mulP 2 (h 0))) (isOGRel_mulP 4 (h 1))) (isOGRel_mulP 5 (h 2))

private lemma isOGRel_matMtilde {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    {u v : Fin 4 → Exp6 → k} (h : ∀ r, IsOGRel k d s (u r) (v r)) (r : Fin 4) :
    IsOGRel k (d + 1) s (matMtilde u r) (matMtilde v r) := by
  revert r; refine fin4_cases_lem ?_ ?_ ?_ ?_
  · exact isOGRel_add (isOGRel_sub (isOGRel_mulP 5 (h 1)) (isOGRel_mulP 4 (h 2))) (isOGRel_mulP 3 (h 3))
  · exact isOGRel_sub (isOGRel_add (isOGRel_neg (isOGRel_mulP 5 (h 0))) (isOGRel_mulP 2 (h 2))) (isOGRel_mulP 1 (h 3))
  · exact isOGRel_add (isOGRel_sub (isOGRel_mulP 4 (h 0)) (isOGRel_mulP 2 (h 1))) (isOGRel_mulP 0 (h 3))
  · exact isOGRel_sub (isOGRel_add (isOGRel_neg (isOGRel_mulP 3 (h 0))) (isOGRel_mulP 1 (h 1))) (isOGRel_mulP 0 (h 2))

private lemma abel_cancel3 {k : Type} [Field k] (x y z a b c : k) :
    (x + a + b) - (y + c + b) + (z + c - a) = x - y + z := by
  have h1 : (x + a + b) - (y + c + b) = (x - y) + (a - c) := by
    simp only [sub_eq_add_neg, neg_add_rev]
    calc x + a + b + (-b + (-c + -y))
        = x + a + ((b + -b) + (-c + -y)) := by rw [add_assoc (x + a), add_assoc b (-b)]
      _ = x + (a + (-y + -c)) := by rw [add_neg_cancel, zero_add, add_comm (-c) (-y), add_assoc]
      _ = (x + -y) + (a + -c) := by rw [← add_assoc a (-y) (-c), add_comm a (-y), add_assoc, ← add_assoc]
  rw [h1]
  simp only [sub_eq_add_neg]
  calc (x + -y) + (a + -c) + (z + c + -a)
      = (x + -y) + ((a + -c) + (z + (c + -a))) := by rw [add_assoc, add_assoc z c (-a)]
    _ = (x + -y) + (z + ((a + -a) + (c + -c))) := by
        congr 1
        rw [add_comm z (c + -a), ← add_assoc (a + -c), add_comm (a + -c) (c + -a)]
        have h0 : (c + -a) + (a + -c) = (a + -a) + (c + -c) := by
          rw [add_assoc c (-a), ← add_assoc (-a) a (-c), add_comm (-a) a,
              add_comm (a + -a) (-c), ← add_assoc c (-c), add_comm (c + -c)]
        rw [h0, add_comm _ z]
    _ = x + -y + z := by simp

private lemma matMtilde_matM {k : Type} [Field k] (v : Fin 4 → Exp6 → k) (r : Fin 4) (α : Exp6) :
    matMtilde (matM v) r α = -(mulQ (v r) α) := by
  have hsh : ∀ (a b : Fin 6) (f : Exp6 → k),
      mulP a (mulP b f) α = f (expShift a b α) := fun a b f => mulP_mulP_eq_shift a b f α
  have hsym : ∀ (a b : Fin 6) (f : Exp6 → k),
      f (expShift b a α) = f (expShift a b α) := by
    intro a b f; congr 1; funext i; simp only [expShift]; omega
  revert r; refine fin4_cases_lem ?_ ?_ ?_ ?_ <;> simp only [matMtilde, matM, mulP, mulQ]
  · change (-(v 0 (expShift 5 0 α)) + v 2 (expShift 5 3 α) + v 3 (expShift 5 4 α)) -
           (-(v 0 (expShift 4 1 α)) - v 1 (expShift 4 3 α) + v 3 (expShift 4 5 α)) +
           (-(v 0 (expShift 3 2 α)) - v 1 (expShift 3 4 α) - v 2 (expShift 3 5 α)) =
           -(v 0 (expShift 0 5 α) - v 0 (expShift 1 4 α) + v 0 (expShift 2 3 α))
    rw [hsym 0 5 (v 0), hsym 1 4 (v 0), hsym 2 3 (v 0), hsym 3 5 (v 2), hsym 4 5 (v 3), hsym 3 4 (v 1)]
    have h := abel_cancel3 (-(v 0 (expShift 0 5 α))) (-(v 0 (expShift 1 4 α))) (-(v 0 (expShift 2 3 α)))
        (v 2 (expShift 3 5 α)) (v 3 (expShift 4 5 α)) (-(v 1 (expShift 3 4 α)))
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg] at h ⊢
    rw [h, add_comm (-(v 0 (expShift 2 3 α))), add_comm (v 0 (expShift 1 4 α))]
  · change -((v 1 (expShift 5 0 α) + v 2 (expShift 5 1 α) + v 3 (expShift 5 2 α))) +
           (-(v 0 (expShift 2 1 α)) - v 1 (expShift 2 3 α) + v 3 (expShift 2 5 α)) -
           (-(v 0 (expShift 1 2 α)) - v 1 (expShift 1 4 α) - v 2 (expShift 1 5 α)) =
           -(v 1 (expShift 0 5 α) - v 1 (expShift 1 4 α) + v 1 (expShift 2 3 α))
    rw [hsym 0 5 (v 1), hsym 1 5 (v 2), hsym 2 5 (v 3), hsym 1 2 (v 0)]
    have h := abel_cancel3 (-(v 1 (expShift 0 5 α))) (-(v 1 (expShift 1 4 α))) (-(v 1 (expShift 2 3 α)))
        (-(v 3 (expShift 2 5 α))) (-(v 2 (expShift 1 5 α))) (-(v 0 (expShift 1 2 α)))
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg] at h ⊢
    calc (-(v 3 (expShift 2 5 α)) + (-(v 2 (expShift 1 5 α)) + -(v 1 (expShift 0 5 α)))) +
          (-(v 0 (expShift 1 2 α)) + -(v 1 (expShift 2 3 α)) + v 3 (expShift 2 5 α)) +
          (v 2 (expShift 1 5 α) + (v 1 (expShift 1 4 α) + v 0 (expShift 1 2 α)))
        = (-(v 1 (expShift 0 5 α)) + -(v 3 (expShift 2 5 α)) + -(v 2 (expShift 1 5 α))) +
          (v 2 (expShift 1 5 α) + (v 0 (expShift 1 2 α) + v 1 (expShift 1 4 α))) +
          (-(v 1 (expShift 2 3 α)) + -(v 0 (expShift 1 2 α)) + v 3 (expShift 2 5 α)) := by
            have hA : -(v 3 (expShift 2 5 α)) + (-(v 2 (expShift 1 5 α)) + -(v 1 (expShift 0 5 α))) =
                -(v 1 (expShift 0 5 α)) + -(v 3 (expShift 2 5 α)) + -(v 2 (expShift 1 5 α)) := by
              rw [add_comm (-(v 2 _)) (-(v 1 _)), ← add_assoc, add_comm (-(v 3 _)) (-(v 1 _))]
            have hB : -(v 0 (expShift 1 2 α)) + -(v 1 (expShift 2 3 α)) + v 3 (expShift 2 5 α) =
                -(v 1 (expShift 2 3 α)) + -(v 0 (expShift 1 2 α)) + v 3 (expShift 2 5 α) := by
              rw [add_comm (-(v 0 _)) (-(v 1 _))]
            have hC : v 2 (expShift 1 5 α) + (v 1 (expShift 1 4 α) + v 0 (expShift 1 2 α)) =
                v 2 (expShift 1 5 α) + (v 0 (expShift 1 2 α) + v 1 (expShift 1 4 α)) := by
              rw [add_comm (v 1 (expShift 1 4 α)) (v 0 _)]
            rw [hA, hB, hC, add_assoc, add_comm (-(v 1 (expShift 2 3 α)) + -(v 0 (expShift 1 2 α)) + v 3 (expShift 2 5 α)), ← add_assoc]
      _ = -(v 1 (expShift 0 5 α)) + v 1 (expShift 1 4 α) + -(v 1 (expShift 2 3 α)) := by
            simpa only [sub_eq_add_neg, neg_add_rev, neg_neg] using h
      _ = -(v 1 (expShift 2 3 α)) + (v 1 (expShift 1 4 α) + -(v 1 (expShift 0 5 α))) := by
            rw [add_comm _ (-(v 1 (expShift 2 3 α))), add_comm (-(v 1 (expShift 0 5 α)))]
  · change (v 1 (expShift 4 0 α) + v 2 (expShift 4 1 α) + v 3 (expShift 4 2 α)) -
           (-(v 0 (expShift 2 0 α)) + v 2 (expShift 2 3 α) + v 3 (expShift 2 4 α)) +
           (-(v 0 (expShift 0 2 α)) - v 1 (expShift 0 4 α) - v 2 (expShift 0 5 α)) =
           -(v 2 (expShift 0 5 α) - v 2 (expShift 1 4 α) + v 2 (expShift 2 3 α))
    rw [hsym 0 4 (v 1), hsym 1 4 (v 2), hsym 2 4 (v 3), hsym 0 2 (v 0)]
    have h := abel_cancel3 (v 2 (expShift 1 4 α)) (v 2 (expShift 2 3 α)) (-(v 2 (expShift 0 5 α)))
        (v 1 (expShift 0 4 α)) (v 3 (expShift 2 4 α)) (-(v 0 (expShift 0 2 α)))
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg] at h ⊢
    calc (v 1 (expShift 0 4 α) + v 2 (expShift 1 4 α) + v 3 (expShift 2 4 α)) +
          (-(v 3 (expShift 2 4 α)) + (-(v 2 (expShift 2 3 α)) + v 0 (expShift 0 2 α))) +
          (-(v 0 (expShift 0 2 α)) + -(v 1 (expShift 0 4 α)) + -(v 2 (expShift 0 5 α)))
        = (v 2 (expShift 1 4 α) + v 1 (expShift 0 4 α) + v 3 (expShift 2 4 α)) +
          (-(v 3 (expShift 2 4 α)) + (v 0 (expShift 0 2 α) + -(v 2 (expShift 2 3 α)))) +
          (-(v 2 (expShift 0 5 α)) + -(v 0 (expShift 0 2 α)) + -(v 1 (expShift 0 4 α))) := by
            rw [add_comm (v 1 _) (v 2 _), add_comm (-(v 2 (expShift 2 3 α))) (v 0 _),
                add_comm (-(v 0 (expShift 0 2 α)) + -(v 1 (expShift 0 4 α))) (-(v 2 (expShift 0 5 α))),
                ← add_assoc (-(v 2 (expShift 0 5 α)))]
      _ = v 2 (expShift 1 4 α) + -(v 2 (expShift 2 3 α)) + -(v 2 (expShift 0 5 α)) := h
      _ = -(v 2 (expShift 2 3 α)) + (v 2 (expShift 1 4 α) + -(v 2 (expShift 0 5 α))) := by
            rw [add_comm (v 2 (expShift 1 4 α)) (-(v 2 (expShift 2 3 α))), add_assoc]
  · change -((v 1 (expShift 3 0 α) + v 2 (expShift 3 1 α) + v 3 (expShift 3 2 α))) +
           (-(v 0 (expShift 1 0 α)) + v 2 (expShift 1 3 α) + v 3 (expShift 1 4 α)) -
           (-(v 0 (expShift 0 1 α)) - v 1 (expShift 0 3 α) + v 3 (expShift 0 5 α)) =
           -(v 3 (expShift 0 5 α) - v 3 (expShift 1 4 α) + v 3 (expShift 2 3 α))
    rw [hsym 0 3 (v 1), hsym 1 3 (v 2), hsym 2 3 (v 3), hsym 0 1 (v 0)]
    have h := abel_cancel3 (-(v 3 (expShift 2 3 α))) (v 3 (expShift 0 5 α)) (v 3 (expShift 1 4 α))
        (-(v 2 (expShift 1 3 α))) (-(v 1 (expShift 0 3 α))) (-(v 0 (expShift 0 1 α)))
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg] at h ⊢
    calc (-(v 3 (expShift 2 3 α)) + (-(v 2 (expShift 1 3 α)) + -(v 1 (expShift 0 3 α)))) +
          (-(v 0 (expShift 0 1 α)) + v 2 (expShift 1 3 α) + v 3 (expShift 1 4 α)) +
          (-(v 3 (expShift 0 5 α)) + (v 1 (expShift 0 3 α) + v 0 (expShift 0 1 α)))
        = (-(v 3 (expShift 2 3 α)) + -(v 2 (expShift 1 3 α)) + -(v 1 (expShift 0 3 α))) +
          (v 1 (expShift 0 3 α) + (v 0 (expShift 0 1 α) + -(v 3 (expShift 0 5 α)))) +
          (v 3 (expShift 1 4 α) + -(v 0 (expShift 0 1 α)) + v 2 (expShift 1 3 α)) := by
            rw [← add_assoc (-(v 3 (expShift 2 3 α))),
                add_assoc (-(v 3 (expShift 2 3 α)) + -(v 2 (expShift 1 3 α)) + -(v 1 (expShift 0 3 α))),
                add_comm (-(v 0 (expShift 0 1 α)) + v 2 (expShift 1 3 α) + v 3 (expShift 1 4 α)),
                ← add_assoc]
            congr 1
            · congr 1
              rw [add_comm (-(v 3 (expShift 0 5 α))), add_assoc, add_comm (v 0 (expShift 0 1 α))]
            · rw [add_comm (-(v 0 (expShift 0 1 α)) + v 2 (expShift 1 3 α)) (v 3 (expShift 1 4 α)),
                  ← add_assoc]
      _ = -(v 3 (expShift 2 3 α)) + -(v 3 (expShift 0 5 α)) + v 3 (expShift 1 4 α) := by
            simpa only [sub_eq_add_neg, neg_add_rev, neg_neg] using h
      _ = -(v 3 (expShift 2 3 α)) + (v 3 (expShift 1 4 α) + -(v 3 (expShift 0 5 α))) := by
            rw [add_assoc, add_comm (-(v 3 (expShift 0 5 α)))]

private lemma matM_matMtilde {k : Type} [Field k] (v : Fin 4 → Exp6 → k) (r : Fin 4) (α : Exp6) :
    matM (matMtilde v) r α = -(mulQ (v r) α) := by
  have hsym : ∀ (a b : Fin 6) (f : Exp6 → k),
      f (expShift b a α) = f (expShift a b α) := by
    intro a b f; congr 1; funext i; simp only [expShift]; omega
  revert r; refine fin4_cases_lem ?_ ?_ ?_ ?_ <;> simp only [matM, matMtilde, mulP, mulQ]
  · change (-(v 0 (expShift 0 5 α)) + v 2 (expShift 0 2 α) - v 3 (expShift 0 1 α)) +
           (v 0 (expShift 1 4 α) - v 1 (expShift 1 2 α) + v 3 (expShift 1 0 α)) +
           (-(v 0 (expShift 2 3 α)) + v 1 (expShift 2 1 α) - v 2 (expShift 2 0 α)) =
           -(v 0 (expShift 0 5 α) - v 0 (expShift 1 4 α) + v 0 (expShift 2 3 α))
    rw [hsym 0 1 (v 3), hsym 0 2 (v 2), hsym 1 2 (v 1)]
    have h := abel_cancel3 (-(v 0 (expShift 0 5 α))) (-(v 0 (expShift 1 4 α))) (-(v 0 (expShift 2 3 α)))
        (v 2 (expShift 0 2 α)) (-(v 3 (expShift 0 1 α))) (v 1 (expShift 1 2 α))
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg] at h ⊢
    calc -(v 0 (expShift 0 5 α)) + v 2 (expShift 0 2 α) + -(v 3 (expShift 0 1 α)) +
          (v 0 (expShift 1 4 α) + -(v 1 (expShift 1 2 α)) + v 3 (expShift 0 1 α)) +
          (-(v 0 (expShift 2 3 α)) + v 1 (expShift 1 2 α) + -(v 2 (expShift 0 2 α)))
        = -(v 0 (expShift 0 5 α)) + v 2 (expShift 0 2 α) + -(v 3 (expShift 0 1 α)) +
          (v 3 (expShift 0 1 α) + (-(v 1 (expShift 1 2 α)) + v 0 (expShift 1 4 α))) +
          (-(v 0 (expShift 2 3 α)) + v 1 (expShift 1 2 α) + -(v 2 (expShift 0 2 α))) := by
            congr 2; rw [add_comm _ (v 3 _), add_comm (v 0 _) (-(v 1 _))]
      _ = -(v 0 (expShift 0 5 α)) + v 0 (expShift 1 4 α) + -(v 0 (expShift 2 3 α)) := h
      _ = -(v 0 (expShift 2 3 α)) + (v 0 (expShift 1 4 α) + -(v 0 (expShift 0 5 α))) := by
            rw [add_comm _ (-(v 0 (expShift 2 3 α))), add_comm (-(v 0 (expShift 0 5 α)))]
  · change -((v 1 (expShift 0 5 α) - v 2 (expShift 0 4 α) + v 3 (expShift 0 3 α))) +
           (v 0 (expShift 3 4 α) - v 1 (expShift 3 2 α) + v 3 (expShift 3 0 α)) +
           (-(v 0 (expShift 4 3 α)) + v 1 (expShift 4 1 α) - v 2 (expShift 4 0 α)) =
           -(v 1 (expShift 0 5 α) - v 1 (expShift 1 4 α) + v 1 (expShift 2 3 α))
    rw [hsym 0 3 (v 3), hsym 0 4 (v 2), hsym 1 4 (v 1), hsym 2 3 (v 1), hsym 3 4 (v 0)]
    have h := abel_cancel3 (-(v 1 (expShift 0 5 α))) (-(v 1 (expShift 1 4 α))) (-(v 1 (expShift 2 3 α)))
        (v 2 (expShift 0 4 α)) (-(v 3 (expShift 0 3 α))) (-(v 0 (expShift 3 4 α)))
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg] at h ⊢
    calc (-(v 3 (expShift 0 3 α)) + (v 2 (expShift 0 4 α) + -(v 1 (expShift 0 5 α)))) +
          (v 0 (expShift 3 4 α) + -(v 1 (expShift 2 3 α)) + v 3 (expShift 0 3 α)) +
          (-(v 0 (expShift 3 4 α)) + v 1 (expShift 1 4 α) + -(v 2 (expShift 0 4 α)))
        = (-(v 1 (expShift 0 5 α)) + v 2 (expShift 0 4 α) + -(v 3 (expShift 0 3 α))) +
          (v 3 (expShift 0 3 α) + (v 0 (expShift 3 4 α) + -(v 1 (expShift 2 3 α)))) +
          (v 1 (expShift 1 4 α) + -(v 0 (expShift 3 4 α)) + -(v 2 (expShift 0 4 α))) := by
            congr 1
            · congr 1
              · rw [add_comm (-(v 3 _)), add_comm (v 2 _) (-(v 1 _))]
              · rw [add_comm _ (v 3 _)]
            · rw [add_comm (-(v 0 _)) (v 1 _)]
      _ = -(v 1 (expShift 0 5 α)) + -(v 1 (expShift 2 3 α)) + v 1 (expShift 1 4 α) := by
            have h' := abel_cancel3 (-(v 1 (expShift 0 5 α))) (v 1 (expShift 2 3 α)) (v 1 (expShift 1 4 α))
              (v 2 (expShift 0 4 α)) (-(v 3 (expShift 0 3 α))) (-(v 0 (expShift 3 4 α)))
            simpa only [sub_eq_add_neg, neg_add_rev, neg_neg] using h'
      _ = -(v 1 (expShift 2 3 α)) + (v 1 (expShift 1 4 α) + -(v 1 (expShift 0 5 α))) := by
            rw [add_comm (-(v 1 (expShift 0 5 α))), add_assoc, add_comm (-(v 1 (expShift 0 5 α)))]
  · change -((v 1 (expShift 1 5 α) - v 2 (expShift 1 4 α) + v 3 (expShift 1 3 α))) -
           (-(v 0 (expShift 3 5 α)) + v 2 (expShift 3 2 α) - v 3 (expShift 3 1 α)) +
           (-(v 0 (expShift 5 3 α)) + v 1 (expShift 5 1 α) - v 2 (expShift 5 0 α)) =
           -(v 2 (expShift 0 5 α) - v 2 (expShift 1 4 α) + v 2 (expShift 2 3 α))
    rw [hsym 0 5 (v 2), hsym 1 3 (v 3), hsym 1 5 (v 1), hsym 2 3 (v 2), hsym 3 5 (v 0)]
    have h := abel_cancel3 (v 2 (expShift 1 4 α)) (v 2 (expShift 2 3 α)) (-(v 2 (expShift 0 5 α)))
        (-(v 1 (expShift 1 5 α))) (-(v 3 (expShift 1 3 α))) (-(v 0 (expShift 3 5 α)))
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg] at h ⊢
    calc (-(v 3 (expShift 1 3 α)) + (v 2 (expShift 1 4 α) + -(v 1 (expShift 1 5 α)))) +
          (v 3 (expShift 1 3 α) + (-(v 2 (expShift 2 3 α)) + v 0 (expShift 3 5 α))) +
          (-(v 0 (expShift 3 5 α)) + v 1 (expShift 1 5 α) + -(v 2 (expShift 0 5 α)))
        = (v 2 (expShift 1 4 α) + -(v 1 (expShift 1 5 α)) + -(v 3 (expShift 1 3 α))) +
          (v 3 (expShift 1 3 α) + (v 0 (expShift 3 5 α) + -(v 2 (expShift 2 3 α)))) +
          (-(v 2 (expShift 0 5 α)) + -(v 0 (expShift 3 5 α)) + v 1 (expShift 1 5 α)) := by
            congr 1
            · congr 1
              · rw [add_comm (-(v 3 _))]
              · rw [add_comm (-(v 2 _)) (v 0 _)]
            · rw [add_comm _ (-(v 2 (expShift 0 5 α))), ← add_assoc]
      _ = v 2 (expShift 1 4 α) + -(v 2 (expShift 2 3 α)) + -(v 2 (expShift 0 5 α)) := h
      _ = -(v 2 (expShift 2 3 α)) + (v 2 (expShift 1 4 α) + -(v 2 (expShift 0 5 α))) := by
            rw [add_comm (v 2 (expShift 1 4 α)), add_assoc]
  · change -((v 1 (expShift 2 5 α) - v 2 (expShift 2 4 α) + v 3 (expShift 2 3 α))) -
           (-(v 0 (expShift 4 5 α)) + v 2 (expShift 4 2 α) - v 3 (expShift 4 1 α)) -
           (v 0 (expShift 5 4 α) - v 1 (expShift 5 2 α) + v 3 (expShift 5 0 α)) =
           -(v 3 (expShift 0 5 α) - v 3 (expShift 1 4 α) + v 3 (expShift 2 3 α))
    rw [hsym 0 5 (v 3), hsym 1 4 (v 3), hsym 2 4 (v 2), hsym 2 5 (v 1), hsym 4 5 (v 0)]
    have h := abel_cancel3 (-(v 3 (expShift 2 3 α))) (-(v 3 (expShift 1 4 α))) (-(v 3 (expShift 0 5 α)))
        (-(v 1 (expShift 2 5 α))) (v 2 (expShift 2 4 α)) (-(v 0 (expShift 4 5 α)))
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg] at h ⊢
    calc (-(v 3 (expShift 2 3 α)) + (v 2 (expShift 2 4 α) + -(v 1 (expShift 2 5 α)))) +
          (v 3 (expShift 1 4 α) + (-(v 2 (expShift 2 4 α)) + v 0 (expShift 4 5 α))) +
          (-(v 3 (expShift 0 5 α)) + (v 1 (expShift 2 5 α) + -(v 0 (expShift 4 5 α))))
        = (-(v 3 (expShift 2 3 α)) + -(v 1 (expShift 2 5 α)) + v 2 (expShift 2 4 α)) +
          (-(v 2 (expShift 2 4 α)) + (v 0 (expShift 4 5 α) + v 3 (expShift 1 4 α))) +
          (-(v 3 (expShift 0 5 α)) + -(v 0 (expShift 4 5 α)) + v 1 (expShift 2 5 α)) := by
            congr 1
            · congr 1
              · rw [add_comm (v 2 _) (-(v 1 _)), ← add_assoc]
              · rw [add_comm (v 3 _), add_assoc, add_comm (v 0 _)]
            · rw [add_comm (v 1 _) (-(v 0 _)), ← add_assoc]
      _ = -(v 3 (expShift 2 3 α)) + v 3 (expShift 1 4 α) + -(v 3 (expShift 0 5 α)) := h
      _ = -(v 3 (expShift 2 3 α)) + (v 3 (expShift 1 4 α) + -(v 3 (expShift 0 5 α))) := by
            rw [add_assoc]

/-! ### Explicit Chart Homotopies `matK` and `matKtilde` on each `U_a` (`a ∈ Fin 6`) -/

private def matK {k : Type} [Field k] (a : Fin 6) (w : Fin 4 → Exp6 → k) : Fin 4 → Exp6 → k :=
  match a with
  | ⟨0, _⟩ => fun r α => match r with
    | ⟨0, _⟩ => -(mulPInv 0 (w 1) α) | ⟨1, _⟩ => mulPInv 0 (w 0) α | _ => 0
  | ⟨1, _⟩ => fun r α => match r with
    | ⟨0, _⟩ => -(mulPInv 1 (w 2) α) | ⟨2, _⟩ => mulPInv 1 (w 0) α | _ => 0
  | ⟨2, _⟩ => fun r α => match r with
    | ⟨0, _⟩ => -(mulPInv 2 (w 3) α) | ⟨3, _⟩ => mulPInv 2 (w 0) α | _ => 0
  | ⟨3, _⟩ => fun r α => match r with
    | ⟨1, _⟩ => -(mulPInv 3 (w 2) α) | ⟨2, _⟩ => mulPInv 3 (w 1) α | _ => 0
  | ⟨4, _⟩ => fun r α => match r with
    | ⟨1, _⟩ => -(mulPInv 4 (w 3) α) | ⟨3, _⟩ => mulPInv 4 (w 1) α | _ => 0
  | ⟨5, _⟩ => fun r α => match r with
    | ⟨2, _⟩ => -(mulPInv 5 (w 3) α) | ⟨3, _⟩ => mulPInv 5 (w 2) α | _ => 0

private def matKtilde {k : Type} [Field k] (a : Fin 6) (v : Fin 4 → Exp6 → k) : Fin 4 → Exp6 → k :=
  match a with
  | ⟨0, _⟩ => fun r α => match r with
    | ⟨2, _⟩ => -(mulPInv 0 (v 3) α) | ⟨3, _⟩ => mulPInv 0 (v 2) α | _ => 0
  | ⟨1, _⟩ => fun r α => match r with
    | ⟨1, _⟩ => mulPInv 1 (v 3) α | ⟨3, _⟩ => -(mulPInv 1 (v 1) α) | _ => 0
  | ⟨2, _⟩ => fun r α => match r with
    | ⟨1, _⟩ => -(mulPInv 2 (v 2) α) | ⟨2, _⟩ => mulPInv 2 (v 1) α | _ => 0
  | ⟨3, _⟩ => fun r α => match r with
    | ⟨0, _⟩ => -(mulPInv 3 (v 3) α) | ⟨3, _⟩ => mulPInv 3 (v 0) α | _ => 0
  | ⟨4, _⟩ => fun r α => match r with
    | ⟨0, _⟩ => mulPInv 4 (v 2) α | ⟨2, _⟩ => -(mulPInv 4 (v 0) α) | _ => 0
  | ⟨5, _⟩ => fun r α => match r with
    | ⟨0, _⟩ => -(mulPInv 5 (v 1) α) | ⟨1, _⟩ => mulPInv 5 (v 0) α | _ => 0

private lemma isOP5_matK {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    (a : Fin 6) (ha : s.hasVert a) {w : Fin 4 → Exp6 → k} (hw : ∀ r, IsOP5 k d s (w r)) (r : Fin 4) :
    IsOP5 k (d - 1) s (matK a w r) := by
  revert a ha r; refine fin6_cases_lem ?_ ?_ ?_ ?_ ?_ ?_ <;> (intro ha; refine fin4_cases_lem ?_ ?_ ?_ ?_)
  all_goals first
    | exact isOP5_zero (d - 1) s
    | exact isOP5_mulPInv _ ha (hw _)
    | exact isOP5_neg (isOP5_mulPInv _ ha (hw _))

private lemma isOP5_matKtilde {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    (a : Fin 6) (ha : s.hasVert a) {v : Fin 4 → Exp6 → k} (hv : ∀ r, IsOP5 k d s (v r)) (r : Fin 4) :
    IsOP5 k (d - 1) s (matKtilde a v r) := by
  revert a ha r; refine fin6_cases_lem ?_ ?_ ?_ ?_ ?_ ?_ <;> (intro ha; refine fin4_cases_lem ?_ ?_ ?_ ?_)
  all_goals first
    | exact isOP5_zero (d - 1) s
    | exact isOP5_mulPInv _ ha (hv _)
    | exact isOP5_neg (isOP5_mulPInv _ ha (hv _))

private lemma isOGRel_matK {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    (a : Fin 6) (ha : s.hasVert a) {w₁ w₂ : Fin 4 → Exp6 → k}
    (hw : ∀ r, IsOGRel k d s (w₁ r) (w₂ r)) (r : Fin 4) :
    IsOGRel k (d - 1) s (matK a w₁ r) (matK a w₂ r) := by
  revert a ha r; refine fin6_cases_lem ?_ ?_ ?_ ?_ ?_ ?_ <;> (intro ha; refine fin4_cases_lem ?_ ?_ ?_ ?_)
  all_goals first
    | exact isOGRel_refl (d - 1) s _
    | exact isOGRel_mulPInv _ ha (hw _)
    | exact isOGRel_neg (isOGRel_mulPInv _ ha (hw _))

private lemma isOGRel_matKtilde {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    (a : Fin 6) (ha : s.hasVert a) {v₁ v₂ : Fin 4 → Exp6 → k}
    (hv : ∀ r, IsOGRel k d s (v₁ r) (v₂ r)) (r : Fin 4) :
    IsOGRel k (d - 1) s (matKtilde a v₁ r) (matKtilde a v₂ r) := by
  revert a ha r; refine fin6_cases_lem ?_ ?_ ?_ ?_ ?_ ?_ <;> (intro ha; refine fin4_cases_lem ?_ ?_ ?_ ?_)
  all_goals first
    | exact isOGRel_refl (d - 1) s _
    | exact isOGRel_mulPInv _ ha (hv _)
    | exact isOGRel_neg (isOGRel_mulPInv _ ha (hv _))


private lemma mulP_neg_fn {k : Type} [Field k] (a : Fin 6) (f : Exp6 → k) (α : Exp6) :
    mulP a (fun β => -(f β)) α = -(mulP a f α) := rfl

private lemma mulP_zero_fn {k : Type} [Field k] (a : Fin 6) (α : Exp6) :
    mulP a (fun _ => (0 : k)) α = 0 := rfl

private lemma mulPInv_add_fn {k : Type} [Field k] (a : Fin 6) (f g : Exp6 → k) (α : Exp6) :
    mulPInv a (fun β => f β + g β) α = mulPInv a f α + mulPInv a g α := rfl

private lemma mulPInv_neg_fn {k : Type} [Field k] (a : Fin 6) (f : Exp6 → k) (α : Exp6) :
    mulPInv a (fun β => -(f β)) α = -(mulPInv a f α) := rfl

private lemma abel_gen_1 {k : Type} [Field k] {x a b a' b' : k}
    (ha : a + a' = 0) (hb : b + b' = 0) : (x + a + b) + (a' + b') = x := by
  rw [add_assoc x a b, add_assoc x (a + b), add_assoc a b (a' + b'),
      ← add_assoc b a' b', add_comm b a', add_assoc a' b b',
      ← add_assoc a a' (b + b'), ha, zero_add, hb, add_zero]

private lemma abel_gen_2 {k : Type} [Field k] {x a b a' b' : k}
    (ha : a + a' = 0) (hb : b + b' = 0) : (a + x + b) + (a' + b') = x := by
  rw [add_comm a x]; exact abel_gen_1 ha hb

private lemma abel_gen_3 {k : Type} [Field k] {x a b a' b' : k}
    (ha : a + a' = 0) (hb : b + b' = 0) : (a + b + x) + (a' + b') = x := by
  rw [add_comm (a + b) x, ← add_assoc x a b]; exact abel_gen_1 ha hb

private lemma abel_gen_4 {k : Type} [Field k] {x a b a' b' : k}
    (ha : a + a' = 0) (hb : b + b' = 0) : (x + (a + b)) + (a' + b') = x := by
  rw [← add_assoc x a b]; exact abel_gen_1 ha hb

private lemma abel_gen_5 {k : Type} [Field k] {x a b a' b' : k}
    (ha : a + a' = 0) (hb : b + b' = 0) : (a + (x + b)) + (a' + b') = x := by
  rw [← add_assoc a x b]; exact abel_gen_2 ha hb

private lemma abel_gen_6 {k : Type} [Field k] {x a b a' b' : k}
    (ha : a + a' = 0) (hb : b + b' = 0) : (a + (b + x)) + (a' + b') = x := by
  rw [← add_assoc a b x]; exact abel_gen_3 ha hb

private lemma abel_gen_1s {k : Type} [Field k] {x a b a' b' : k}
    (ha : a + a' = 0) (hb : b + b' = 0) : (x + a + b) + (b' + a') = x := by
  rw [add_comm b' a']; exact abel_gen_1 ha hb

private lemma abel_gen_2s {k : Type} [Field k] {x a b a' b' : k}
    (ha : a + a' = 0) (hb : b + b' = 0) : (a + x + b) + (b' + a') = x := by
  rw [add_comm b' a']; exact abel_gen_2 ha hb

private lemma abel_gen_3s {k : Type} [Field k] {x a b a' b' : k}
    (ha : a + a' = 0) (hb : b + b' = 0) : (a + b + x) + (b' + a') = x := by
  rw [add_comm b' a']; exact abel_gen_3 ha hb

private lemma homotopy_K_M {k : Type} [Field k] (v : Fin 4 → Exp6 → k) (α : Exp6) :
    ∀ (a : Fin 6) (r : Fin 4), matK a (matM v) r α + matMtilde (matKtilde a v) r α = v r α := by
  refine fin6_cases_mk ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin4_cases_mk ?_ ?_ ?_ ?_
  all_goals
    simp only [matK, matKtilde, matM, matMtilde, fin4_lit0, fin4_lit1, fin4_lit2, fin4_lit3]
    simp only [mulP_neg_fn, mulP_zero_fn,
      mulPInv_add_fn, mulPInv_neg_fn,
      mulP_mulPInv, mulPInv_mulP, mulP_mulPInv_comm,
      sub_eq_add_neg, neg_add_rev, neg_neg, add_zero, zero_add, neg_zero]
  all_goals
    first
      | (apply abel_gen_4 <;> exact add_neg_cancel _)
      | (apply abel_gen_5 <;> first | exact add_neg_cancel _ | exact neg_add_cancel _)
      | (apply abel_gen_6 <;> first | exact add_neg_cancel _ | exact neg_add_cancel _)
      | (apply abel_gen_1s <;> exact add_neg_cancel _)
      | (apply abel_gen_2s <;> first | exact add_neg_cancel _ | exact neg_add_cancel _)
      | (apply abel_gen_3s <;> first | exact add_neg_cancel _ | exact neg_add_cancel _)

private lemma homotopy_Ktilde_Mtilde {k : Type} [Field k] (w : Fin 4 → Exp6 → k) (α : Exp6) :
    ∀ (a : Fin 6) (r : Fin 4), matKtilde a (matMtilde w) r α + matM (matK a w) r α = w r α := by
  refine fin6_cases_mk ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin4_cases_mk ?_ ?_ ?_ ?_
  all_goals
    simp only [matK, matKtilde, matM, matMtilde, fin4_lit0, fin4_lit1, fin4_lit2, fin4_lit3]
    simp only [mulP_neg_fn, mulP_zero_fn,
      mulPInv_add_fn, mulPInv_neg_fn,
      mulP_mulPInv, mulPInv_mulP, mulP_mulPInv_comm,
      sub_eq_add_neg, neg_add_rev, neg_neg, add_zero, zero_add, neg_zero]
  all_goals
    first
      | (apply abel_gen_4 <;> first | exact add_neg_cancel _ | exact neg_add_cancel _)
      | (apply abel_gen_5 <;> first | exact add_neg_cancel _ | exact neg_add_cancel _)
      | (apply abel_gen_6 <;> first | exact add_neg_cancel _ | exact neg_add_cancel _)
      | (apply abel_gen_1s <;> first | exact add_neg_cancel _ | exact neg_add_cancel _)
      | (apply abel_gen_2s <;> first | exact add_neg_cancel _ | exact neg_add_cancel _)
      | (apply abel_gen_3s <;> first | exact add_neg_cancel _ | exact neg_add_cancel _)

private lemma matK_zero_fn {k : Type} [Field k] (a : Fin 6) (r : Fin 4) :
    matK a (fun _ _ => (0 : k)) r = fun _ => 0 := by
  revert a r; refine fin6_cases_mk ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin4_cases_mk ?_ ?_ ?_ ?_
  all_goals (funext α; simp only [matK, mulPInv, neg_zero])

private lemma matKtilde_zero_fn {k : Type} [Field k] (a : Fin 6) (r : Fin 4) :
    matKtilde a (fun _ _ => (0 : k)) r = fun _ => 0 := by
  revert a r; refine fin6_cases_mk ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin4_cases_mk ?_ ?_ ?_ ?_
  all_goals (funext α; simp only [matKtilde, mulPInv, neg_zero])

private lemma exact_M_Mtilde {k : Type} [Field k] (d : Int) {q : Nat} (s : Simplex q)
    {w : Fin 4 → Exp6 → k} (hw : ∀ r, IsOP5 k (d + 1) s (w r))
    (hker : ∀ r, IsOGRel k (d + 2) s (matMtilde w r) (fun _ => 0)) :
    ∃ v : Fin 4 → Exp6 → k, (∀ r, IsOP5 k d s (v r)) ∧
      ∀ r, IsOGRel k (d + 1) s (matM v r) (w r) := by
  let a := s.verts 0
  have ha : s.hasVert a := ⟨0, rfl⟩
  have hdeg1 : d + 1 - 1 = d := by omega
  have hdeg2 : d + 2 - 1 = d + 1 := by omega
  refine ⟨matK a w, fun r => by rw [← hdeg1]; exact isOP5_matK a ha hw r, fun r => ?_⟩
  have h1 : IsOGRel k (d + 1) s (matKtilde a (matMtilde w) r) (fun _ => 0) := by
    have h0 := isOGRel_matKtilde a ha hker r
    rw [hdeg2, matKtilde_zero_fn] at h0
    exact h0
  have h2 := isOGRel_neg h1
  obtain ⟨h, hh, hrel⟩ := h2
  refine ⟨h, hh, fun α => ?_⟩
  have heq := homotopy_Ktilde_Mtilde w α a r
  have hsub : matM (matK a w) r α - w r α = -(matKtilde a (matMtilde w) r α) - -(0 : k) := by
    rw [neg_zero, sub_zero_k]
    have : matKtilde a (matMtilde w) r α + (matM (matK a w) r α - w r α) = 0 := by
      rw [← add_sub_assoc, heq, sub_self]
    calc matM (matK a w) r α - w r α
        = -(matKtilde a (matMtilde w) r α) + (matKtilde a (matMtilde w) r α + (matM (matK a w) r α - w r α)) := by
          rw [← add_assoc, neg_add_cancel, zero_add]
      _ = -(matKtilde a (matMtilde w) r α) := by rw [this, add_zero]
  rw [hsub]
  exact hrel α

private lemma exact_Mtilde_M {k : Type} [Field k] (d : Int) {q : Nat} (s : Simplex q)
    {v : Fin 4 → Exp6 → k} (hv : ∀ r, IsOP5 k (d + 1) s (v r))
    (hker : ∀ r, IsOGRel k (d + 2) s (matM v r) (fun _ => 0)) :
    ∃ w : Fin 4 → Exp6 → k, (∀ r, IsOP5 k d s (w r)) ∧
      ∀ r, IsOGRel k (d + 1) s (matMtilde w r) (v r) := by
  let a := s.verts 0
  have ha : s.hasVert a := ⟨0, rfl⟩
  have hdeg1 : d + 1 - 1 = d := by omega
  have hdeg2 : d + 2 - 1 = d + 1 := by omega
  refine ⟨matKtilde a v, fun r => by rw [← hdeg1]; exact isOP5_matKtilde a ha hv r, fun r => ?_⟩
  have h1 : IsOGRel k (d + 1) s (matK a (matM v) r) (fun _ => 0) := by
    have h0 := isOGRel_matK a ha hker r
    rw [hdeg2, matK_zero_fn] at h0
    exact h0
  have h2 := isOGRel_neg h1
  obtain ⟨h, hh, hrel⟩ := h2
  refine ⟨h, hh, fun α => ?_⟩
  have heq := homotopy_K_M v α a r
  have hsub : matMtilde (matKtilde a v) r α - v r α = -(matK a (matM v) r α) - -(0 : k) := by
    rw [neg_zero, sub_zero_k]
    have : matK a (matM v) r α + (matMtilde (matKtilde a v) r α - v r α) = 0 := by
      rw [← add_sub_assoc, heq, sub_self]
    calc matMtilde (matKtilde a v) r α - v r α
        = -(matK a (matM v) r α) + (matK a (matM v) r α + (matMtilde (matKtilde a v) r α - v r α)) := by
          rw [← add_assoc, neg_add_cancel, zero_add]
      _ = -(matK a (matM v) r α) := by rw [this, add_zero]
  rw [hsub]
  exact hrel α

/-! ## Section 2. Constructive Finite Choice and Quotient Dimension Theory -/

private lemma fin_exists_choice {α : Type} :
    ∀ {n : Nat} {P : Fin n → α → Prop},
      (∀ i : Fin n, ∃ x : α, P i x) → ∃ f : Fin n → α, ∀ i : Fin n, P i (f i)
  | 0, _, _ => ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | _ + 1, _, h => by
    obtain ⟨x0, hx0⟩ := h 0
    obtain ⟨f, hf⟩ := fin_exists_choice (fun i => h i.succ)
    refine ⟨fun i => Fin.cases x0 f i, fun i => ?_⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact hx0
    · exact hf j

private lemma exists_ne_zero_fin {k : Type} [Field k] [DecidableEq k] :
    ∀ {n : Nat} (b : Fin n → k), (¬ ∀ i : Fin n, b i = 0) → ∃ i : Fin n, b i ≠ 0
  | 0, _, h => False.elim (h (fun i => Fin.elim0 i))
  | _ + 1, b, h =>
    if h0 : b 0 = 0 then by
      have htail : ¬ ∀ i : Fin _, b i.succ = 0 := by
        intro ht
        apply h; intro i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact h0
        · exact ht j
      obtain ⟨j, hj⟩ := exists_ne_zero_fin (fun i => b i.succ) htail
      exact ⟨j.succ, hj⟩
    else ⟨0, h0⟩

private lemma abel_sub_eq_add_sub {k : Type} [Field k] (a b c : k) :
    a - c = (a - b) + (b - c) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b), neg_add_cancel, zero_add]

private def dropIdx {m : Nat} (p : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

private def liftVec {k : Type} [Field k] {m : Nat} (p : Fin (m + 1)) (w : Fin m → k) :
    Fin (m + 1) → k :=
  fun q =>
    if hlt : q.val < p.val then w ⟨q.val, by omega⟩
    else if hgt : p.val < q.val then w ⟨q.val - 1, by omega⟩
    else 0

private lemma liftVec_at_p {k : Type} [Field k] {m : Nat} (p : Fin (m + 1)) (w : Fin m → k) :
    liftVec p w p = 0 := by
  simp only [liftVec, Nat.lt_irrefl, ↓reduceDIte]

private lemma liftVec_dropIdx {k : Type} [Field k] {m : Nat} (p : Fin (m + 1))
    (w : Fin m → k) (i : Fin m) : liftVec p w (dropIdx p i) = w i := by
  simp only [liftVec, dropIdx]
  by_cases hi : i.val < p.val
  · simp only [hi, ↓reduceIte, ↓reduceDIte]
  · have h1 : ¬ (i.val + 1 < p.val) := by omega
    have h2 : p.val < i.val + 1 := by omega
    simp only [hi, ↓reduceIte, h1, h2, ↓reduceDIte]
    congr 1

private lemma finSum_liftVec {k : Type} [Field k] :
    ∀ {m : Nat} (p : Fin (m + 1)) (w : Fin m → k) (f : Fin (m + 1) → k),
      finSum (fun q : Fin (m + 1) => liftVec p w q * f q) =
      finSum (fun i : Fin m => w i * f (dropIdx p i))
  | 0, p, w, f => by
    have hp : p = 0 := Fin.ext (by omega)
    subst hp
    simp only [finSum, liftVec_at_p, zero_mul, add_zero]
  | m + 1, p, w, f => by
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨p', rfl⟩
    · rw [finSum, liftVec_at_p, zero_mul, zero_add]
      refine finSum_congr (fun i => ?_)
      have h1 : ¬ (i.succ.val < (0 : Fin (m + 2)).val) := by simp
      have h2 : (0 : Fin (m + 2)).val < i.succ.val := by simp
      have hd : dropIdx (0 : Fin (m + 2)) i = i.succ := by
        apply Fin.ext; simp [dropIdx]
      rw [hd]
      simp only [liftVec, h1, h2, ↓reduceDIte]
      congr 2
    · conv => lhs; rw [finSum]
      conv => rhs; rw [finSum]
      have h0lt : (0 : Fin (m + 2)).val < p'.succ.val := by simp
      have h0l : liftVec p'.succ w 0 = w 0 := by
        simp only [liftVec, h0lt, ↓reduceDIte]; rfl
      have h0d : dropIdx p'.succ 0 = 0 := by
        apply Fin.ext; simp [dropIdx]
      rw [h0l, h0d]
      congr 1
      have hstep := finSum_liftVec p' (fun i => w i.succ) (fun q => f q.succ)
      have hlhs : finSum (fun j : Fin (m + 1) => liftVec p'.succ w j.succ * f j.succ) =
          finSum (fun j : Fin (m + 1) => liftVec p' (fun i => w i.succ) j * f j.succ) := by
        refine finSum_congr (fun j => ?_)
        congr 1
        simp only [liftVec, Fin.val_succ]
        by_cases hj : j.val < p'.val
        · have hj' : j.val + 1 < p'.val + 1 := by omega
          simp only [hj, hj', ↓reduceDIte]; rfl
        · have hj' : ¬ (j.val + 1 < p'.val + 1) := by omega
          simp only [hj, hj', ↓reduceDIte]
          by_cases hgt : p'.val < j.val
          · have hgt' : p'.val + 1 < j.val + 1 := by omega
            simp only [hgt, hgt', ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
          · have hgt' : ¬ (p'.val + 1 < j.val + 1) := by omega
            simp only [hgt, hgt', ↓reduceDIte]
      have hrhs : finSum (fun i : Fin m => w i.succ * f (dropIdx p'.succ i.succ)) =
          finSum (fun i : Fin m => w i.succ * f (dropIdx p' i).succ) := by
        refine finSum_congr (fun i => ?_)
        congr 2; apply Fin.ext; simp only [dropIdx, Fin.val_succ]
        by_cases hi : i.val < p'.val
        · have hi' : i.val + 1 < p'.val + 1 := by omega
          simp only [hi, hi', ↓reduceIte]
        · have hi' : ¬ (i.val + 1 < p'.val + 1) := by omega
          simp only [hi, hi', ↓reduceIte]
      rw [hlhs, hrhs]; exact hstep

private lemma finSum_split_at {k : Type} [Field k] :
    ∀ {m : Nat} (p : Fin (m + 1)) (f : Fin (m + 1) → k),
      finSum f = f p + finSum (fun i : Fin m => f (dropIdx p i))
  | 0, p, f => by
    have hp : p = 0 := Fin.ext (by omega)
    subst hp; simp only [finSum, add_zero]
  | m + 1, p, f => by
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨p', rfl⟩
    · rw [finSum]
      exact congrArg (f 0 + ·) (finSum_congr (fun i => by congr 1))
    · conv => lhs; rw [finSum]
      conv => rhs; rw [finSum]
      have h0d : dropIdx p'.succ 0 = 0 := by apply Fin.ext; simp [dropIdx]
      rw [h0d]
      have hstep := finSum_split_at p' (fun j => f j.succ)
      rw [hstep, add_left_comm_k]
      congr 2
      refine finSum_congr (fun i => ?_)
      congr 1; apply Fin.ext; simp only [dropIdx, Fin.val_succ]
      by_cases hi : i.val < p'.val
      · have hi' : i.val + 1 < p'.val + 1 := by omega
        simp only [hi, hi', ↓reduceIte]
      · have hi' : ¬ (i.val + 1 < p'.val + 1) := by omega
        simp only [hi, hi', ↓reduceIte]

private def IsSubspace (k : Type) [Field k] {ι : Type} (W : (ι → k) → Prop) : Prop :=
  W (fun _ => 0) ∧
  (∀ u v, W u → W v → W (fun x => u x + v x)) ∧
  (∀ a u, W u → W (fun x => a * u x))

private lemma IsSubspace.neg {k : Type} [Field k] {ι : Type} {W : (ι → k) → Prop}
    (hW : IsSubspace k W) (u : ι → k) (hu : W u) : W (fun x => -(u x)) := by
  have h := hW.2.2 (-1) u hu
  have heq : (fun x => (-1 : k) * u x) = (fun x => -(u x)) := by
    funext x; rw [neg_mul, one_mul]
  rwa [heq] at h

private lemma IsSubspace.sub {k : Type} [Field k] {ι : Type} {W : (ι → k) → Prop}
    (hW : IsSubspace k W) (u v : ι → k) (hu : W u) (hv : W v) : W (fun x => u x - v x) := by
  have h := hW.2.1 u (fun x => -(v x)) hu (hW.neg v hv)
  have heq : (fun x => u x + -(v x)) = (fun x => u x - v x) := by
    funext x; rw [← sub_eq_add_neg]
  rwa [heq] at h

private lemma IsSubspace.finSum_mem {k : Type} [Field k] {ι : Type} {W : (ι → k) → Prop}
    (hW : IsSubspace k W) : ∀ {n : Nat} (F : Fin n → ι → k), (∀ i, W (F i)) →
      W (fun x => finSum (fun i => F i x))
  | 0, _, _ => hW.1
  | _ + 1, F, hF => hW.2.1 _ _ (hF 0) (hW.finSum_mem (fun i => F i.succ) (fun i => hF i.succ))

private lemma IsSubspace.linComb {k : Type} [Field k] {ι : Type} {W : (ι → k) → Prop}
    (hW : IsSubspace k W) {n : Nat} (a : Fin n → k) {e : Fin n → ι → k} (he : ∀ i, W (e i)) :
    W (fun x => finSum (fun i => a i * e i x)) :=
  hW.finSum_mem (fun i x => a i * e i x) (fun i => hW.2.2 (a i) (e i) (he i))

private def HasDim (k : Type) [Field k] {ι : Type} (Z B : (ι → k) → Prop) (n : Nat) : Prop :=
  ∃ e : Fin n → ι → k,
    (∀ j : Fin n, Z (e j)) ∧
    (∀ a : Fin n → k, B (fun x => finSum (fun j => a j * e j x)) → ∀ j : Fin n, a j = 0) ∧
    (∀ z : ι → k, Z z → ∃ a : Fin n → k, B (fun x => z x - finSum (fun j => a j * e j x)))

private structure LinMap (k : Type) [Field k] {ι₁ ι₂ : Type}
    (Z₁ B₁ : (ι₁ → k) → Prop) (Z₂ B₂ : (ι₂ → k) → Prop) where
  fn : (ι₁ → k) → (ι₂ → k)
  map_add : ∀ u v x, fn (fun y => u y + v y) x = fn u x + fn v x
  map_smul : ∀ a u x, fn (fun y => a * u y) x = a * fn u x
  map_Z : ∀ u, Z₁ u → Z₂ (fn u)
  map_B : ∀ u, B₁ u → B₂ (fn u)

private lemma LinMap.map_zero {k : Type} [Field k] {ι₁ ι₂ : Type}
    {Z₁ B₁ : (ι₁ → k) → Prop} {Z₂ B₂ : (ι₂ → k) → Prop}
    (f : LinMap k Z₁ B₁ Z₂ B₂) (x : ι₂) : f.fn (fun _ => 0) x = 0 := by
  have h := f.map_smul 0 (fun _ => 0) x
  have h0 : (fun (_ : ι₁) => (0 : k) * 0) = (fun _ => 0) := by funext _; exact zero_mul 0
  rw [h0, zero_mul] at h; exact h

private lemma LinMap.map_sub {k : Type} [Field k] {ι₁ ι₂ : Type}
    {Z₁ B₁ : (ι₁ → k) → Prop} {Z₂ B₂ : (ι₂ → k) → Prop}
    (f : LinMap k Z₁ B₁ Z₂ B₂) (u v : ι₁ → k) (x : ι₂) :
    f.fn (fun y => u y - v y) x = f.fn u x - f.fn v x := by
  have h1 : (fun y => u y - v y) = (fun y => u y + (-1 : k) * v y) := by
    funext y; rw [sub_eq_add_neg, neg_mul, one_mul]
  rw [h1, f.map_add, f.map_smul, neg_mul, one_mul, ← sub_eq_add_neg]

private lemma LinMap.map_finSum {k : Type} [Field k] {ι₁ ι₂ : Type}
    {Z₁ B₁ : (ι₁ → k) → Prop} {Z₂ B₂ : (ι₂ → k) → Prop}
    (f : LinMap k Z₁ B₁ Z₂ B₂) :
    ∀ {n : Nat} (F : Fin n → ι₁ → k) (x : ι₂),
      f.fn (fun y => finSum (fun i => F i y)) x = finSum (fun i => f.fn (F i) x)
  | 0, _, x => f.map_zero x
  | _ + 1, F, x => by
    simp only [finSum]
    rw [f.map_add, f.map_finSum (fun i => F i.succ) x]

private lemma LinMap.map_linComb {k : Type} [Field k] {ι₁ ι₂ : Type}
    {Z₁ B₁ : (ι₁ → k) → Prop} {Z₂ B₂ : (ι₂ → k) → Prop}
    (f : LinMap k Z₁ B₁ Z₂ B₂) {n : Nat} (a : Fin n → k) (e : Fin n → ι₁ → k) (x : ι₂) :
    f.fn (fun y => finSum (fun i => a i * e i y)) x = finSum (fun i => a i * f.fn (e i) x) := by
  rw [f.map_finSum (fun i y => a i * e i y) x]
  exact finSum_congr (fun i => f.map_smul (a i) (e i) x)

private lemma hasDim_zero_iff {k : Type} [Field k] {ι : Type}
    {Z B : (ι → k) → Prop} :
    HasDim k Z B 0 ↔ ∀ z, Z z → B z := by
  constructor
  · intro ⟨e, _, _, hspan⟩ z hz
    obtain ⟨a, ha⟩ := hspan z hz
    have heq : (fun x => z x - finSum (fun j : Fin 0 => a j * e j x)) = z := by
      funext x; simp only [finSum, sub_zero_k]
    rwa [heq] at ha
  · intro h
    let e0 : Fin 0 → ι → k := fun j => Fin.elim0 j
    refine ⟨e0, fun j => Fin.elim0 j, fun _ _ j => Fin.elim0 j, fun z hz => ⟨Fin.elim0, ?_⟩⟩
    have heq : (fun x => z x - finSum (fun j : Fin 0 => (Fin.elim0 j : k) * e0 j x)) = z := by
      funext x; simp only [finSum, sub_zero_k]
    rw [heq]; exact h z hz

private lemma hasDim_of_iso {k : Type} [Field k] {ι₁ ι₂ : Type}
    {Z₁ B₁ : (ι₁ → k) → Prop} {Z₂ B₂ : (ι₂ → k) → Prop}
    (hZ₁ : IsSubspace k Z₁) (hB₂ : IsSubspace k B₂)
    (f : LinMap k Z₁ B₁ Z₂ B₂)
    (hinj : ∀ u, Z₁ u → B₂ (f.fn u) → B₁ u)
    (hsurj : ∀ v, Z₂ v → ∃ u, Z₁ u ∧ B₂ (fun x => v x - f.fn u x))
    {n : Nat} (h1 : HasDim k Z₁ B₁ n) : HasDim k Z₂ B₂ n := by
  obtain ⟨e, heZ, heInd, heSpan⟩ := h1
  refine ⟨fun j => f.fn (e j), fun j => f.map_Z _ (heZ j), ?_, ?_⟩
  · intro a ha
    apply heInd a
    apply hinj _ (hZ₁.linComb a heZ)
    have heq : f.fn (fun y => finSum (fun j => a j * e j y)) =
        (fun x => finSum (fun j => a j * f.fn (e j) x)) :=
      funext (fun x => f.map_linComb a e x)
    rwa [heq]
  · intro v hv
    obtain ⟨u, huZ, huv⟩ := hsurj v hv
    obtain ⟨a, ha⟩ := heSpan u huZ
    refine ⟨a, ?_⟩
    have hfa := f.map_B _ ha
    have heq : (fun x => v x - finSum (fun j => a j * f.fn (e j) x)) =
        (fun x => (v x - f.fn u x) + f.fn (fun y => u y - finSum (fun j => a j * e j y)) x) := by
      funext x
      rw [f.map_sub, f.map_linComb]
      exact abel_sub_eq_add_sub _ _ _
    rw [heq]
    exact hB₂.2.1 _ _ huv hfa

private lemma hasDim_of_iso_inv {k : Type} [Field k] {ι₁ ι₂ : Type}
    {Z₁ B₁ : (ι₁ → k) → Prop} {Z₂ B₂ : (ι₂ → k) → Prop}
    (hZ₁ : IsSubspace k Z₁) (hB₂ : IsSubspace k B₂)
    (f : LinMap k Z₁ B₁ Z₂ B₂)
    (hinj : ∀ u, Z₁ u → B₂ (f.fn u) → B₁ u)
    (hsurj : ∀ v, Z₂ v → ∃ u, Z₁ u ∧ B₂ (fun x => v x - f.fn u x))
    {n : Nat} (h2 : HasDim k Z₂ B₂ n) : HasDim k Z₁ B₁ n := by
  obtain ⟨e, heZ, heInd, heSpan⟩ := h2
  obtain ⟨u, hu⟩ := fin_exists_choice (fun j => hsurj (e j) (heZ j))
  refine ⟨u, fun j => (hu j).1, ?_, ?_⟩
  · intro a ha
    have hfa : B₂ (fun x => finSum (fun j => a j * f.fn (u j) x)) := by
      have h1 := f.map_B _ ha
      have heq : f.fn (fun y => finSum (fun j => a j * u j y)) =
          (fun x => finSum (fun j => a j * f.fn (u j) x)) :=
        funext (fun x => f.map_linComb a u x)
      rwa [heq] at h1
    have hdiff : B₂ (fun x => finSum (fun j => a j * (e j x - f.fn (u j) x))) :=
      hB₂.linComb a (fun j => (hu j).2)
    have hsum := hB₂.2.1 _ _ hdiff hfa
    have heq : (fun x => finSum (fun j => a j * (e j x - f.fn (u j) x)) +
        finSum (fun j => a j * f.fn (u j) x)) =
        (fun x => finSum (fun j => a j * e j x)) := by
      funext x
      rw [← finSum_add]
      exact finSum_congr (fun j => by rw [mul_sub, sub_add_cancel])
    rw [heq] at hsum
    exact heInd a hsum
  · intro z hz
    obtain ⟨a, ha⟩ := heSpan (f.fn z) (f.map_Z z hz)
    refine ⟨a, ?_⟩
    have hdiff : B₂ (fun x => finSum (fun j => a j * (e j x - f.fn (u j) x))) :=
      hB₂.linComb a (fun j => (hu j).2)
    have hsum := hB₂.2.1 _ _ ha hdiff
    have hfz : B₂ (f.fn (fun y => z y - finSum (fun j => a j * u j y))) := by
      have heq : (fun x => (f.fn z x - finSum (fun j => a j * e j x)) +
          finSum (fun j => a j * (e j x - f.fn (u j) x))) =
          f.fn (fun y => z y - finSum (fun j => a j * u j y)) := by
        funext x
        rw [f.map_sub, f.map_linComb]
        have h1 : finSum (fun j => a j * (e j x - f.fn (u j) x)) =
            finSum (fun j => a j * e j x) - finSum (fun j => a j * f.fn (u j) x) := by
          rw [← finSum_sub]
          exact finSum_congr (fun j => mul_sub _ _ _)
        rw [h1]
        exact (abel_sub_eq_add_sub _ _ _).symm
      rwa [heq] at hsum
    exact hinj _ (hZ₁.sub _ _ hz (hZ₁.linComb a (fun j => (hu j).1))) hfz

private lemma steinitz_extend {k : Type} [Field k] [DecidableEq k] {ι : Type}
    {Z B : (ι → k) → Prop} (hB : IsSubspace k B) :
    ∀ {r m : Nat} (u : Fin r → ι → k) (e : Fin m → ι → k),
      (∀ i, Z (u i)) →
      (∀ a : Fin r → k, B (fun x => finSum (fun i => a i * u i x)) → ∀ i, a i = 0) →
      (∀ j, Z (e j)) →
      (∀ b : Fin m → k, B (fun x => finSum (fun j => b j * e j x)) → ∀ j, b j = 0) →
      (∀ z, Z z → ∃ b : Fin m → k, B (fun x => z x - finSum (fun j => b j * e j x))) →
      r ≤ m ∧ ∃ w : Fin (m - r) → ι → k,
        (∀ j, Z (w j)) ∧
        (∀ a : Fin r → k, ∀ b : Fin (m - r) → k,
          B (fun x => finSum (fun i => a i * u i x) + finSum (fun j => b j * w j x)) →
          (∀ i, a i = 0) ∧ (∀ j, b j = 0)) ∧
        (∀ z, Z z → ∃ (a : Fin r → k) (b : Fin (m - r) → k),
          B (fun x => z x - (finSum (fun i => a i * u i x) + finSum (fun j => b j * w j x))))
  | 0, m, u, e, _, _, heZ, heInd, heSpan => by
    refine ⟨Nat.zero_le m, fun j => e ⟨j.val, by omega⟩, fun j => heZ _, ?_, ?_⟩
    · intro a b hab
      refine ⟨fun i => Fin.elim0 i, fun j => ?_⟩
      have heq : (fun x => finSum (fun i : Fin 0 => a i * u i x) +
          finSum (fun j : Fin (m - 0) => b j * e ⟨j.val, by omega⟩ x)) =
          (fun x => finSum (fun j : Fin m => b ⟨j.val, by omega⟩ * e j x)) := by
        funext x; simp only [finSum, zero_add]
        have hsub : m - 0 = m := Nat.sub_zero m
        cases hsub; rfl
      rw [heq] at hab
      exact heInd (fun j' : Fin m => b ⟨j'.val, by omega⟩) hab ⟨j.val, by omega⟩
    · intro z hz
      obtain ⟨b, hb⟩ := heSpan z hz
      refine ⟨Fin.elim0, fun j => b ⟨j.val, by omega⟩, ?_⟩
      have heq : (fun x => z x - (finSum (fun i : Fin 0 => (Fin.elim0 i : k) * u i x) +
          finSum (fun j : Fin (m - 0) => b ⟨j.val, by omega⟩ * e ⟨j.val, by omega⟩ x))) =
          (fun x => z x - finSum (fun j : Fin m => b j * e j x)) := by
        funext x; simp only [finSum, zero_add]
        have hsub : m - 0 = m := Nat.sub_zero m
        cases hsub; rfl
      rw [heq]; exact hb
  | r + 1, m, u, e, huZ, huInd, heZ, heInd, heSpan => by
    have hu'Ind : ∀ a : Fin r → k, B (fun x => finSum (fun i => a i * u i.succ x)) → ∀ i, a i = 0 := by
      intro a ha i
      have h0 := huInd (Fin.cases 0 a) (by
        have heq : (fun x => finSum (fun j : Fin (r + 1) => Fin.cases 0 a j * u j x)) =
            (fun x => finSum (fun j : Fin r => a j * u j.succ x)) := by
          funext x; simp only [finSum, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
        rwa [heq]) i.succ
      simpa only [Fin.cases_succ] using h0
    obtain ⟨hle, w, hwZ, hwInd, hwSpan⟩ :=
      steinitz_extend hB (fun i : Fin r => u i.succ) e (fun i => huZ i.succ) hu'Ind heZ heInd heSpan
    obtain ⟨a0, b0, hu0B⟩ := hwSpan (u 0) (huZ 0)
    have hb0_ne : ¬ ∀ j : Fin (m - r), b0 j = 0 := by
      intro hbz
      have hu0B' : B (fun x => finSum (fun j : Fin (r + 1) => Fin.cases (1 : k) (fun i => -(a0 i)) j * u j x)) := by
        have heq : (fun x => finSum (fun j : Fin (r + 1) => Fin.cases (1 : k) (fun i => -(a0 i)) j * u j x)) =
            (fun x => u 0 x - (finSum (fun i : Fin r => a0 i * u i.succ x) +
              finSum (fun j : Fin (m - r) => b0 j * w j x))) := by
          funext x
          have hzb : finSum (fun j : Fin (m - r) => b0 j * w j x) = 0 :=
            (finSum_congr (fun j => by rw [hbz j, zero_mul])).trans (finSum_zero _)
          rw [hzb, add_zero]
          simp only [finSum, Fin.cases_zero, Fin.cases_succ, one_mul, sub_eq_add_neg]
          congr 1
          rw [← finSum_neg]
          exact finSum_congr (fun i => neg_mul (a0 i) (u i.succ x))
        rw [heq]; exact hu0B
      have h10 := huInd _ hu0B' 0
      simp only [Fin.cases_zero] at h10
      exact one_ne_zero_k h10
    obtain ⟨p, hp⟩ := exists_ne_zero_fin b0 hb0_ne
    have hmr_pos : 0 < m - r := Nat.lt_of_le_of_lt (Nat.zero_le p.val) p.isLt
    have hle' : r + 1 ≤ m := by omega
    have hmr_eq : m - r = (m - (r + 1)) + 1 := by omega
    let p' : Fin ((m - (r + 1)) + 1) := ⟨p.val, by omega⟩
    let w' : Fin (m - (r + 1)) → ι → k := fun j => w ⟨(dropIdx p' j).val, by omega⟩
    refine ⟨hle', w', fun j => hwZ _, ?_, ?_⟩
    · intro a b hab
      have hcomb : B (fun x => finSum (fun i : Fin r => (a i.succ + a 0 * a0 i) * u i.succ x) +
          finSum (fun j : Fin (m - r) =>
            (liftVec p' b ⟨j.val, by omega⟩ + a 0 * b0 j) * w j x)) := by
        have hsub := hB.sub _ _ hab (hB.2.2 (a 0) _ hu0B)
        have heq : (fun x => (finSum (fun i : Fin (r + 1) => a i * u i x) +
            finSum (fun j : Fin (m - (r + 1)) => b j * w' j x)) -
            a 0 * (u 0 x - (finSum (fun i : Fin r => a0 i * u i.succ x) +
              finSum (fun j : Fin (m - r) => b0 j * w j x)))) =
            (fun x => finSum (fun i : Fin r => (a i.succ + a 0 * a0 i) * u i.succ x) +
              finSum (fun j : Fin (m - r) =>
                (liftVec p' b ⟨j.val, by omega⟩ + a 0 * b0 j) * w j x)) := by
          funext x
          simp only [finSum]
          have hl : finSum (fun j : Fin (m - r) => liftVec p' b ⟨j.val, by omega⟩ * w j x) =
              finSum (fun j : Fin (m - (r + 1)) => b j * w' j x) := by
            have h1 := finSum_liftVec p' b (fun q : Fin ((m - (r + 1)) + 1) => w ⟨q.val, by omega⟩ x)
            have h2 : finSum (fun j : Fin (m - r) => liftVec p' b ⟨j.val, by omega⟩ * w j x) =
                finSum (fun q : Fin ((m - (r + 1)) + 1) => liftVec p' b q * w ⟨q.val, by omega⟩ x) :=
              finSum_cast hmr_eq (fun j => liftVec p' b ⟨j.val, by omega⟩ * w j x)
            rw [h2, h1]
          have hr1 : finSum (fun i : Fin r => (a i.succ + a 0 * a0 i) * u i.succ x) =
              finSum (fun i : Fin r => a i.succ * u i.succ x) +
              a 0 * finSum (fun i : Fin r => a0 i * u i.succ x) := by
            rw [← finSum_mul_left, ← finSum_add]
            exact finSum_congr (fun i => by rw [add_mul, mul_assoc])
          have hr2 : finSum (fun j : Fin (m - r) =>
              (liftVec p' b ⟨j.val, by omega⟩ + a 0 * b0 j) * w j x) =
              finSum (fun j : Fin (m - (r + 1)) => b j * w' j x) +
              a 0 * finSum (fun j : Fin (m - r) => b0 j * w j x) := by
            rw [← hl, ← finSum_mul_left, ← finSum_add]
            exact finSum_congr (fun j => by rw [add_mul, mul_assoc])
          rw [hr1, hr2, mul_sub, mul_add]
          let X0 := a 0 * u 0 x
          let X1 := finSum (fun i : Fin r => a i.succ * u i.succ x)
          let X2 := finSum (fun j : Fin (m - (r + 1)) => b j * w' j x)
          let Y1 := a 0 * finSum (fun i : Fin r => a0 i * u i.succ x)
          let Y2 := a 0 * finSum (fun j : Fin (m - r) => b0 j * w j x)
          change (X0 + X1 + X2) - (X0 - (Y1 + Y2)) = (X1 + Y1) + (X2 + Y2)
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg]
          rw [add_assoc X0 X1 X2, add_comm X0 (X1 + X2), add_assoc (X1 + X2) X0,
              ← add_assoc X0 (Y1 + Y2) (-X0), add_comm X0 (Y1 + Y2), add_assoc (Y1 + Y2) X0 (-X0),
              add_neg_cancel, add_zero]
          rw [add_assoc X1 X2, ← add_assoc X2 Y1 Y2, add_comm X2 Y1, add_assoc Y1 X2 Y2, ← add_assoc X1 Y1]
        rw [← heq]; exact hsub
      obtain ⟨ha', hb'⟩ := hwInd _ _ hcomb
      have ha0 : a 0 = 0 := by
        have hbp := hb' p
        have hlp : liftVec p' b ⟨p.val, by omega⟩ = 0 := liftVec_at_p p' b
        rw [hlp, zero_add] at hbp
        exact mul_eq_zero_left_k hbp hp
      refine ⟨fun i => ?_, fun j => ?_⟩
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · exact ha0
        · have hi := ha' i'
          rw [ha0, zero_mul, add_zero] at hi; exact hi
      · have hj := hb' ⟨(dropIdx p' j).val, by omega⟩
        rw [ha0, zero_mul, add_zero] at hj
        have hld : liftVec p' b ⟨(dropIdx p' j).val, by omega⟩ = b j := liftVec_dropIdx p' b j
        rwa [hld] at hj
    · intro z hz
      obtain ⟨az, bz, hzB⟩ := hwSpan z hz
      let a' : Fin (r + 1) → k :=
        Fin.cases (bz p * (b0 p)⁻¹) (fun i => az i - bz p * (b0 p)⁻¹ * a0 i)
      let b' : Fin (m - (r + 1)) → k :=
        fun j => bz ⟨(dropIdx p' j).val, by omega⟩ -
          bz p * (b0 p)⁻¹ * b0 ⟨(dropIdx p' j).val, by omega⟩
      refine ⟨a', b', ?_⟩
      have hcomb := hB.2.1 _ _ hzB (hB.2.2 (-(bz p * (b0 p)⁻¹)) _ hu0B)
      have heq : (fun x => z x - (finSum (fun i : Fin (r + 1) => a' i * u i x) +
          finSum (fun j : Fin (m - (r + 1)) => b' j * w' j x))) =
          (fun x => (z x - (finSum (fun i : Fin r => az i * u i.succ x) +
            finSum (fun j : Fin (m - r) => bz j * w j x))) +
            -(bz p * (b0 p)⁻¹) * (u 0 x - (finSum (fun i : Fin r => a0 i * u i.succ x) +
              finSum (fun j : Fin (m - r) => b0 j * w j x)))) := by
        funext x
        have hsp_z : finSum (fun j : Fin (m - r) => bz j * w j x) =
            bz p * w p x + finSum (fun j : Fin (m - (r + 1)) =>
              bz ⟨(dropIdx p' j).val, by omega⟩ * w' j x) := by
          have h1 := finSum_split_at p' (fun q : Fin ((m - (r + 1)) + 1) =>
            bz ⟨q.val, by omega⟩ * w ⟨q.val, by omega⟩ x)
          have h2 : finSum (fun j : Fin (m - r) => bz j * w j x) =
              finSum (fun q : Fin ((m - (r + 1)) + 1) => bz ⟨q.val, by omega⟩ * w ⟨q.val, by omega⟩ x) :=
            finSum_cast hmr_eq (fun j => bz j * w j x)
          rw [h2, h1]
        have hsp_0 : finSum (fun j : Fin (m - r) => b0 j * w j x) =
            b0 p * w p x + finSum (fun j : Fin (m - (r + 1)) =>
              b0 ⟨(dropIdx p' j).val, by omega⟩ * w' j x) := by
          have h1 := finSum_split_at p' (fun q : Fin ((m - (r + 1)) + 1) =>
            b0 ⟨q.val, by omega⟩ * w ⟨q.val, by omega⟩ x)
          have h2 : finSum (fun j : Fin (m - r) => b0 j * w j x) =
              finSum (fun q : Fin ((m - (r + 1)) + 1) => b0 ⟨q.val, by omega⟩ * w ⟨q.val, by omega⟩ x) :=
            finSum_cast hmr_eq (fun j => b0 j * w j x)
          rw [h2, h1]
        simp only [finSum, a', b', Fin.cases_zero, Fin.cases_succ]
        have ha_sub : finSum (fun i : Fin r => (az i - bz p * (b0 p)⁻¹ * a0 i) * u i.succ x) =
            finSum (fun i : Fin r => az i * u i.succ x) -
            (bz p * (b0 p)⁻¹) * finSum (fun i : Fin r => a0 i * u i.succ x) := by
          rw [← finSum_mul_left, ← finSum_sub]
          exact finSum_congr (fun i => by rw [sub_mul, mul_assoc])
        have hb_sub : finSum (fun j : Fin (m - (r + 1)) =>
            (bz ⟨(dropIdx p' j).val, by omega⟩ -
              bz p * (b0 p)⁻¹ * b0 ⟨(dropIdx p' j).val, by omega⟩) * w' j x) =
            finSum (fun j : Fin (m - (r + 1)) => bz ⟨(dropIdx p' j).val, by omega⟩ * w' j x) -
            (bz p * (b0 p)⁻¹) * finSum (fun j : Fin (m - (r + 1)) =>
              b0 ⟨(dropIdx p' j).val, by omega⟩ * w' j x) := by
          rw [← finSum_mul_left, ← finSum_sub]
          exact finSum_congr (fun j => by rw [sub_mul, mul_assoc])
        rw [ha_sub, hb_sub, hsp_z, hsp_0]
        let c := bz p * (b0 p)⁻¹
        have hcb : c * b0 p = bz p := by
          dsimp only [c]; rw [mul_assoc, inv_mul_cancel_k hp, mul_one]
        let Zx := z x
        let U0 := u 0 x
        let Az := finSum (fun i : Fin r => az i * u i.succ x)
        let A0 := finSum (fun i : Fin r => a0 i * u i.succ x)
        let Bz := finSum (fun j : Fin (m - (r + 1)) => bz ⟨(dropIdx p' j).val, by omega⟩ * w' j x)
        let B0 := finSum (fun j : Fin (m - (r + 1)) => b0 ⟨(dropIdx p' j).val, by omega⟩ * w' j x)
        let Wp := w p x
        change Zx - ((c * U0 + (Az - c * A0)) + (Bz - c * B0)) =
            (Zx - (Az + (bz p * Wp + Bz))) + -c * (U0 - (A0 + (b0 p * Wp + B0)))
        have hcancel : c * (b0 p * Wp) = bz p * Wp := by rw [← mul_assoc, hcb]
        rw [neg_mul, mul_sub, mul_add, mul_add, hcancel]
        -- Both sides equal Zx - c*U0 - Az + c*A0 - Bz + c*B0
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
            neg_add_rev, neg_add_rev, neg_add_rev, neg_add_rev, neg_add_rev, neg_add_rev, neg_add_rev,
            neg_add_rev, neg_add_rev, neg_neg, neg_neg, neg_neg]
        exact steinitz_abel_helper Zx Bz (bz p * Wp) Az (c * B0) (c * A0) (c * U0)
      rw [heq]; exact hcomb

private lemma hasDim_ses_right {k : Type} [Field k] [DecidableEq k] {ι₁ ι₂ ι₃ : Type}
    {Z₁ B₁ : (ι₁ → k) → Prop} {Z₂ B₂ : (ι₂ → k) → Prop} {Z₃ B₃ : (ι₃ → k) → Prop}
    (hZ₁ : IsSubspace k Z₁) (hZ₂ : IsSubspace k Z₂)
    (hB₂ : IsSubspace k B₂) (hB₃ : IsSubspace k B₃)
    (f : LinMap k Z₁ B₁ Z₂ B₂) (g : LinMap k Z₂ B₂ Z₃ B₃)
    (hfg : ∀ u, Z₁ u → B₃ (g.fn (f.fn u)))
    (hfinj : ∀ u, Z₁ u → B₂ (f.fn u) → B₁ u)
    (hexact : ∀ v, Z₂ v → B₃ (g.fn v) → ∃ u, Z₁ u ∧ B₂ (fun x => v x - f.fn u x))
    (hgsurj : ∀ w, Z₃ w → ∃ v, Z₂ v ∧ B₃ (fun x => w x - g.fn v x))
    {n₁ n₂ : Nat} (h1 : HasDim k Z₁ B₁ n₁) (h2 : HasDim k Z₂ B₂ n₂) :
    n₁ ≤ n₂ ∧ HasDim k Z₃ B₃ (n₂ - n₁) := by
  obtain ⟨e₁, he₁Z, he₁Ind, he₁Span⟩ := h1
  obtain ⟨e₂, he₂Z, he₂Ind, he₂Span⟩ := h2
  have hfe₁Ind : ∀ a : Fin n₁ → k, B₂ (fun x => finSum (fun i => a i * f.fn (e₁ i) x)) → ∀ i, a i = 0 := by
    intro a ha
    apply he₁Ind a
    apply hfinj _ (hZ₁.linComb a he₁Z)
    have heq : f.fn (fun y => finSum (fun i => a i * e₁ i y)) =
        (fun x => finSum (fun i => a i * f.fn (e₁ i) x)) :=
      funext (fun x => f.map_linComb a e₁ x)
    rwa [heq]
  obtain ⟨hle, w, hwZ, hwInd, hwSpan⟩ :=
    steinitz_extend hB₂ (fun i => f.fn (e₁ i)) e₂ (fun i => f.map_Z _ (he₁Z i)) hfe₁Ind he₂Z he₂Ind he₂Span
  refine ⟨hle, fun j => g.fn (w j), fun j => g.map_Z _ (hwZ j), ?_, ?_⟩
  · intro b hb
    have hgw : B₃ (g.fn (fun y => finSum (fun j => b j * w j y))) := by
      have heq : g.fn (fun y => finSum (fun j => b j * w j y)) =
          (fun x => finSum (fun j => b j * g.fn (w j) x)) :=
        funext (fun x => g.map_linComb b w x)
      rwa [heq]
    obtain ⟨u, huZ, hwu⟩ := hexact _ (hZ₂.linComb b hwZ) hgw
    obtain ⟨a, ha⟩ := he₁Span u huZ
    have hfa := f.map_B _ ha
    have hcomb : B₂ (fun x => finSum (fun i => (-(a i)) * f.fn (e₁ i) x) +
        finSum (fun j => b j * w j x)) := by
      have hsum := hB₂.2.1 _ _ hwu hfa
      have heq : (fun x => (finSum (fun j => b j * w j x) - f.fn u x) +
          f.fn (fun y => u y - finSum (fun i => a i * e₁ i y)) x) =
          (fun x => finSum (fun i => (-(a i)) * f.fn (e₁ i) x) +
            finSum (fun j => b j * w j x)) := by
        funext x
        rw [f.map_sub, f.map_linComb, ← abel_sub_eq_add_sub, sub_eq_add_neg, add_comm, ← finSum_neg]
        congr 1; exact finSum_congr (fun i => (neg_mul (a i) (f.fn (e₁ i) x)).symm)
      rwa [heq] at hsum
    exact (hwInd (fun i => -(a i)) b hcomb).2
  · intro z hz
    obtain ⟨v, hvZ, hzv⟩ := hgsurj z hz
    obtain ⟨a, b, hvab⟩ := hwSpan v hvZ
    refine ⟨b, ?_⟩
    have hgvab := g.map_B _ hvab
    have hgf := hfg _ (hZ₁.linComb a he₁Z)
    have hsum := hB₃.2.1 _ _ (hB₃.2.1 _ _ hzv hgvab) hgf
    have heq : (fun x => (z x - g.fn v x) +
        g.fn (fun y => v y - (finSum (fun i => a i * f.fn (e₁ i) y) +
          finSum (fun j => b j * w j y))) x +
        g.fn (f.fn (fun y => finSum (fun i => a i * e₁ i y))) x) =
        (fun x => z x - finSum (fun j => b j * g.fn (w j) x)) := by
      funext x
      rw [g.map_sub, g.map_add, g.map_linComb, g.map_linComb]
      have hfeq : g.fn (f.fn (fun y => finSum (fun i => a i * e₁ i y))) x =
          finSum (fun i => a i * g.fn (f.fn (e₁ i)) x) := by
        have h1 : f.fn (fun y => finSum (fun i => a i * e₁ i y)) =
            (fun y => finSum (fun i => a i * f.fn (e₁ i) y)) :=
          funext (fun y => f.map_linComb a e₁ y)
        rw [h1, g.map_linComb]
      rw [hfeq, ← abel_sub_eq_add_sub, sub_eq_add_neg, neg_add_rev, add_assoc, add_assoc]
      rw [neg_add_cancel, add_zero, ← sub_eq_add_neg]
    rwa [heq] at hsum

private lemma hasDim_ses_left {k : Type} [Field k] [DecidableEq k] {ι₁ ι₂ ι₃ : Type}
    {Z₁ B₁ : (ι₁ → k) → Prop} {Z₂ B₂ : (ι₂ → k) → Prop} {Z₃ B₃ : (ι₃ → k) → Prop}
    (hZ₁ : IsSubspace k Z₁) (hZ₂ : IsSubspace k Z₂)
    (hB₂ : IsSubspace k B₂) (hB₃ : IsSubspace k B₃)
    (f : LinMap k Z₁ B₁ Z₂ B₂) (g : LinMap k Z₂ B₂ Z₃ B₃)
    (hfg : ∀ u, Z₁ u → B₃ (g.fn (f.fn u)))
    (hfinj : ∀ u, Z₁ u → B₂ (f.fn u) → B₁ u)
    (hexact : ∀ v, Z₂ v → B₃ (g.fn v) → ∃ u, Z₁ u ∧ B₂ (fun x => v x - f.fn u x))
    (hgsurj : ∀ w, Z₃ w → ∃ v, Z₂ v ∧ B₃ (fun x => w x - g.fn v x))
    {n₂ n₃ : Nat} (h2 : HasDim k Z₂ B₂ n₂) (h3 : HasDim k Z₃ B₃ n₃) :
    n₃ ≤ n₂ ∧ HasDim k Z₁ B₁ (n₂ - n₃) := by
  obtain ⟨e₂, he₂Z, he₂Ind, he₂Span⟩ := h2
  obtain ⟨e₃, he₃Z, he₃Ind, he₃Span⟩ := h3
  obtain ⟨l₃, hl₃⟩ := fin_exists_choice (fun j : Fin n₃ => hgsurj (e₃ j) (he₃Z j))
  have hl₃Ind : ∀ a : Fin n₃ → k, B₂ (fun x => finSum (fun j => a j * l₃ j x)) → ∀ j, a j = 0 := by
    intro a ha
    apply he₃Ind a
    have hga := g.map_B _ ha
    have hdiff := hB₃.linComb a (fun j => (hl₃ j).2)
    have hsum := hB₃.2.1 _ _ hdiff hga
    have heq : (fun x => finSum (fun j => a j * (e₃ j x - g.fn (l₃ j) x)) +
        g.fn (fun y => finSum (fun j => a j * l₃ j y)) x) =
        (fun x => finSum (fun j => a j * e₃ j x)) := by
      funext x
      rw [g.map_linComb, ← finSum_add]
      exact finSum_congr (fun j => by rw [mul_sub, sub_add_cancel])
    rwa [heq] at hsum
  obtain ⟨hle, w, hwZ, hwInd, hwSpan⟩ :=
    steinitz_extend hB₂ l₃ e₂ (fun j => (hl₃ j).1) hl₃Ind he₂Z he₂Ind he₂Span
  -- Project each w j into ker(g) = im(f)
  have hex_u : ∀ j : Fin (n₂ - n₃), ∃ u : ι₁ → k, ∃ c : Fin n₃ → k,
      Z₁ u ∧ B₂ (fun x => (w j x - finSum (fun i => c i * l₃ i x)) - f.fn u x) := by
    intro j
    obtain ⟨c, hc⟩ := he₃Span (g.fn (w j)) (g.map_Z _ (hwZ j))
    have hgv : B₃ (g.fn (fun y => w j y - finSum (fun i => c i * l₃ i y))) := by
      have hdiff := hB₃.linComb c (fun i => (hl₃ i).2)
      have hsum := hB₃.2.1 _ _ hc hdiff
      have heq : (fun x => (g.fn (w j) x - finSum (fun i => c i * e₃ i x)) +
          finSum (fun i => c i * (e₃ i x - g.fn (l₃ i) x))) =
          g.fn (fun y => w j y - finSum (fun i => c i * l₃ i y)) := by
        funext x
        rw [g.map_sub, g.map_linComb]
        have h1 : finSum (fun i => c i * (e₃ i x - g.fn (l₃ i) x)) =
            finSum (fun i => c i * e₃ i x) - finSum (fun i => c i * g.fn (l₃ i) x) := by
          rw [← finSum_sub]; exact finSum_congr (fun i => mul_sub _ _ _)
        rw [h1, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
            ← add_assoc (-(finSum (fun i => c i * e₃ i x))), neg_add_cancel, zero_add]
      rwa [heq] at hsum
    obtain ⟨u, huZ, hfu⟩ := hexact _ (hZ₂.sub _ _ (hwZ j) (hZ₂.linComb c (fun i => (hl₃ i).1))) hgv
    exact ⟨u, c, huZ, hfu⟩
  obtain ⟨uc, huc⟩ := fin_exists_choice (P := fun j (p : (ι₁ → k) × (Fin n₃ → k)) =>
    Z₁ p.1 ∧ B₂ (fun x => (w j x - finSum (fun i => p.2 i * l₃ i x)) - f.fn p.1 x))
    (fun j => by obtain ⟨u, c, h1, h2⟩ := hex_u j; exact ⟨(u, c), h1, h2⟩)
  let e₁ : Fin (n₂ - n₃) → ι₁ → k := fun j => (uc j).1
  let cc : Fin (n₂ - n₃) → Fin n₃ → k := fun j => (uc j).2
  refine ⟨hle, e₁, fun j => (huc j).1, ?_, ?_⟩
  · intro b hb
    have hfb := f.map_B _ (f.map_B _ hb |> fun _ => hb)
    -- Wait: f.map_B _ hb gives B₂ (f.fn (∑ b_j e₁_j))!
    have hdiff := hB₂.linComb b (fun j => (huc j).2)
    have hsum := hB₂.2.1 _ _ hdiff hfb
    have heq : (fun x => finSum (fun j => b j * ((w j x - finSum (fun i => cc j i * l₃ i x)) - f.fn (e₁ j) x)) +
        f.fn (fun y => finSum (fun j => b j * e₁ j y)) x) =
        (fun x => finSum (fun i => (-(finSum (fun j => b j * cc j i))) * l₃ i x) +
          finSum (fun j => b j * w j x)) := by
      funext x
      rw [f.map_linComb]
      have h1 : finSum (fun j => b j * ((w j x - finSum (fun i => cc j i * l₃ i x)) - f.fn (e₁ j) x)) +
          finSum (fun j => b j * f.fn (e₁ j) x) =
          finSum (fun j => b j * w j x) - finSum (fun j => b j * finSum (fun i => cc j i * l₃ i x)) := by
        rw [← finSum_add, ← finSum_sub]
        exact finSum_congr (fun j => by rw [mul_sub, sub_add_cancel, mul_sub])
      rw [h1, sub_eq_add_neg, add_comm]
      congr 1
      have hswap : finSum (fun j => b j * finSum (fun i => cc j i * l₃ i x)) =
          finSum (fun i => finSum (fun j => b j * cc j i) * l₃ i x) := by
        have h2 : finSum (fun j => b j * finSum (fun i => cc j i * l₃ i x)) =
            finSum (fun j => finSum (fun i => (b j * cc j i) * l₃ i x)) :=
          finSum_congr (fun j => by rw [← finSum_mul_left]; exact finSum_congr (fun i => (mul_assoc _ _ _).symm))
        rw [h2, finSum_comm]
        exact finSum_congr (fun i => finSum_mul_right (fun j => b j * cc j i) (l₃ i x))
      rw [hswap, ← finSum_neg]
      exact finSum_congr (fun i => (neg_mul _ _).symm)
    rw [heq] at hsum
    exact (hwInd _ b hsum).2
  · intro u huZ
    obtain ⟨a, b, hfu⟩ := hwSpan (f.fn u) (f.map_Z _ huZ)
    refine ⟨b, ?_⟩
    -- Show a + ∑ b_j cc_j = 0 by applying g!
    have hdiff := hB₂.linComb b (fun j => (huc j).2)
    have hcomb := hB₂.2.1 _ _ hfu hdiff
    -- hcomb : B₂ (f.fn (u - ∑ b_j e₁_j) - ∑ (a_i + ∑ b_j cc_j_i) l₃_i)
    have ha_zero : ∀ i : Fin n₃, a i + finSum (fun j => b j * cc j i) = 0 := by
      apply he₃Ind
      have hgcomb := g.map_B _ hcomb
      have hgfu := hfg _ (hZ₁.sub _ _ huZ (hZ₁.linComb b (fun j => (huc j).1)))
      have hgd := hB₃.linComb (fun i => a i + finSum (fun j => b j * cc j i)) (fun i => (hl₃ i).2)
      have hall := hB₃.2.1 _ _ hgd (hB₃.sub _ _ hgfu hgcomb)
      have heq : (fun x => finSum (fun i => (a i + finSum (fun j => b j * cc j i)) * (e₃ i x - g.fn (l₃ i) x)) +
          (g.fn (f.fn (fun y => u y - finSum (fun j => b j * e₁ j y))) x -
           g.fn (fun y => (f.fn u y - (finSum (fun i => a i * l₃ i y) + finSum (fun j => b j * w j y))) +
             finSum (fun j => b j * ((w j y - finSum (fun i => cc j i * l₃ i y)) - f.fn (e₁ j) y))) x)) =
          (fun x => finSum (fun i => (a i + finSum (fun j => b j * cc j i)) * e₃ i x)) := by
        funext x
        have hinner : (fun y => (f.fn u y - (finSum (fun i => a i * l₃ i y) + finSum (fun j => b j * w j y))) +
            finSum (fun j => b j * ((w j y - finSum (fun i => cc j i * l₃ i y)) - f.fn (e₁ j) y))) =
            (fun y => f.fn (fun z => u z - finSum (fun j => b j * e₁ j z)) y -
              finSum (fun i => (a i + finSum (fun j => b j * cc j i)) * l₃ i y)) := by
          funext y
          rw [f.map_sub, f.map_linComb]
          have h1 : finSum (fun j => b j * ((w j y - finSum (fun i => cc j i * l₃ i y)) - f.fn (e₁ j) y)) =
              finSum (fun j => b j * w j y) - finSum (fun i => finSum (fun j => b j * cc j i) * l₃ i y) -
              finSum (fun j => b j * f.fn (e₁ j) y) := by
            have hswap : finSum (fun j => b j * finSum (fun i => cc j i * l₃ i y)) =
                finSum (fun i => finSum (fun j => b j * cc j i) * l₃ i y) := by
              have h2 : finSum (fun j => b j * finSum (fun i => cc j i * l₃ i y)) =
                  finSum (fun j => finSum (fun i => (b j * cc j i) * l₃ i y)) :=
                finSum_congr (fun j => by rw [← finSum_mul_left]; exact finSum_congr (fun i => (mul_assoc _ _ _).symm))
              rw [h2, finSum_comm]
              exact finSum_congr (fun i => finSum_mul_right (fun j => b j * cc j i) (l₃ i y))
            rw [← hswap, ← finSum_sub, ← finSum_sub]
            exact finSum_congr (fun j => by rw [mul_sub, mul_sub])
          have h2 : finSum (fun i => (a i + finSum (fun j => b j * cc j i)) * l₃ i y) =
              finSum (fun i => a i * l₃ i y) + finSum (fun i => finSum (fun j => b j * cc j i) * l₃ i y) := by
            rw [← finSum_add]; exact finSum_congr (fun i => add_mul _ _ _)
          rw [h1, h2]
          let Fu := f.fn u y
          let Al := finSum (fun i => a i * l₃ i y)
          let Bw := finSum (fun j => b j * w j y)
          let Cl := finSum (fun i => finSum (fun j => b j * cc j i) * l₃ i y)
          let Fe := finSum (fun j => b j * f.fn (e₁ j) y)
          change (Fu - (Al + Bw)) + (Bw - Cl - Fe) = (Fu - Fe) - (Al + Cl)
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
              neg_add_rev, neg_add_rev]
          rw [add_assoc Fu, add_assoc (-Bw), add_left_comm_k (-Bw) (-Al),
              add_assoc Bw (-Cl) (-Fe), ← add_assoc (-Bw) Bw, neg_add_cancel, zero_add]
          rw [add_left_comm_k (-Al) (-Cl), add_comm (-Al) (-Fe), add_left_comm_k (-Cl) (-Fe), ← add_assoc]
        rw [hinner, g.map_sub, g.map_linComb]
        let G1 := g.fn (f.fn (fun z => u z - finSum (fun j => b j * e₁ j z))) x
        let G2 := finSum (fun i => (a i + finSum (fun j => b j * cc j i)) * g.fn (l₃ i) x)
        change finSum (fun i => (a i + finSum (fun j => b j * cc j i)) * (e₃ i x - g.fn (l₃ i) x)) +
            (G1 - (G1 - G2)) = finSum (fun i => (a i + finSum (fun j => b j * cc j i)) * e₃ i x)
        have hsub : G1 - (G1 - G2) = G2 := by
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm G2 (-G1),
              ← add_assoc, add_neg_cancel, zero_add]
        rw [hsub, ← finSum_add]
        exact finSum_congr (fun i => by rw [mul_sub, sub_add_cancel])
      rwa [heq] at hall
    apply hfinj _ (hZ₁.sub _ _ huZ (hZ₁.linComb b (fun j => (huc j).1)))
    have heq2 : f.fn (fun y => u y - finSum (fun j => b j * e₁ j y)) =
        (fun y => (f.fn u y - (finSum (fun i => a i * l₃ i y) + finSum (fun j => b j * w j y))) +
          finSum (fun j => b j * ((w j y - finSum (fun i => cc j i * l₃ i y)) - f.fn (e₁ j) y))) := by
      funext y
      have h0 : finSum (fun i => (a i + finSum (fun j => b j * cc j i)) * l₃ i y) = 0 :=
        (finSum_congr (fun i => by rw [ha_zero i, zero_mul])).trans (finSum_zero _)
      rw [f.map_sub, f.map_linComb]
      have h1 : finSum (fun j => b j * ((w j y - finSum (fun i => cc j i * l₃ i y)) - f.fn (e₁ j) y)) =
          finSum (fun j => b j * w j y) - finSum (fun i => finSum (fun j => b j * cc j i) * l₃ i y) -
          finSum (fun j => b j * f.fn (e₁ j) y) := by
        have hswap : finSum (fun j => b j * finSum (fun i => cc j i * l₃ i y)) =
            finSum (fun i => finSum (fun j => b j * cc j i) * l₃ i y) := by
          have h2 : finSum (fun j => b j * finSum (fun i => cc j i * l₃ i y)) =
              finSum (fun j => finSum (fun i => (b j * cc j i) * l₃ i y)) :=
            finSum_congr (fun j => by rw [← finSum_mul_left]; exact finSum_congr (fun i => (mul_assoc _ _ _).symm))
          rw [h2, finSum_comm]
          exact finSum_congr (fun i => finSum_mul_right (fun j => b j * cc j i) (l₃ i y))
        rw [← hswap, ← finSum_sub, ← finSum_sub]
        exact finSum_congr (fun j => by rw [mul_sub, mul_sub])
      have h2 : finSum (fun i => a i * l₃ i y) + finSum (fun i => finSum (fun j => b j * cc j i) * l₃ i y) = 0 := by
        rw [← finSum_add]
        have h3 := h0
        simpa only [add_mul] using h3
      rw [h1]
      let Fu := f.fn u y
      let Al := finSum (fun i => a i * l₃ i y)
      let Bw := finSum (fun j => b j * w j y)
      let Cl := finSum (fun i => finSum (fun j => b j * cc j i) * l₃ i y)
      let Fe := finSum (fun j => b j * f.fn (e₁ j) y)
      change Fu - Fe = (Fu - (Al + Bw)) + (Bw - Cl - Fe)
      symm
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev]
      rw [add_assoc Fu, add_assoc (-Bw), add_left_comm_k (-Bw) (-Al),
          add_assoc Bw (-Cl) (-Fe), ← add_assoc (-Bw) Bw, neg_add_cancel, zero_add]
      rw [← add_assoc (-Al) (-Cl), ← neg_add_rev, add_comm Cl Al, h2, neg_zero, zero_add]
    rw [heq2]; exact hcomb

private lemma hasCohomDim1_iff_hasDim {k : Type} [Field k] {q : Nat}
    (Z B : (Simplex q → Exp6 → k) → Prop) (n : Nat) :
    HasCohomDim1 k Z B n ↔
    HasDim k (fun f : Simplex q × Exp6 → k => Z (fun s α => f (s, α)))
             (fun f : Simplex q × Exp6 → k => B (fun s α => f (s, α))) n := by
  constructor
  · intro ⟨e, heZ, heInd, heSpan⟩
    refine ⟨fun j p => e j p.1 p.2, heZ, heInd, fun z hz => heSpan (fun s α => z (s, α)) hz⟩
  · intro ⟨e, heZ, heInd, heSpan⟩
    refine ⟨fun j s α => e j (s, α), heZ, heInd, fun z hz => heSpan (fun p => z p.1 p.2) hz⟩

private lemma hasCohomDim4_iff_hasDim {k : Type} [Field k] {q : Nat}
    (Z B : (Simplex q → Fin 4 → Exp6 → k) → Prop) (n : Nat) :
    HasCohomDim4 k Z B n ↔
    HasDim k (fun f : (Simplex q × Fin 4) × Exp6 → k => Z (fun s r α => f ((s, r), α)))
             (fun f : (Simplex q × Fin 4) × Exp6 → k => B (fun s r α => f ((s, r), α))) n := by
  constructor
  · intro ⟨e, heZ, heInd, heSpan⟩
    refine ⟨fun j p => e j p.1.1 p.1.2 p.2, heZ, heInd, fun z hz => heSpan (fun s r α => z ((s, r), α)) hz⟩
  · intro ⟨e, heZ, heInd, heSpan⟩
    refine ⟨fun j s r α => e j ((s, r), α), heZ, heInd, fun z hz => heSpan (fun p => z p.1.1 p.1.2 p.2) hz⟩

/-! ## Section 3: Čech Cohomology `H^i(ℙ⁵_k, 𝒪_{ℙ⁵}(d))` -/

private def IsOP5Cocycle (k : Type) [Field k] (d : Int) (q : Nat)
    (c : Simplex q → Exp6 → k) : Prop :=
  (∀ s : Simplex q, IsOP5 k d s (c s)) ∧
  (∀ s : Simplex (q + 1), ∀ α : Exp6, cechDiff1 c s α = 0)

private def IsOP5Coboundary (k : Type) [Field k] (d : Int) :
    ∀ (q : Nat), (Simplex q → Exp6 → k) → Prop
  | 0, c => ∀ s : Simplex 0, ∀ α : Exp6, c s α = 0
  | q + 1, c =>
    ∃ b : Simplex q → Exp6 → k,
      (∀ s : Simplex q, IsOP5 k d s (b s)) ∧
      (∀ s : Simplex (q + 1), ∀ α : Exp6, c s α = cechDiff1 b s α)

private def dimOP5 (i : Nat) (d : Int) : Nat :=
  if i = 0 ∧ 0 ≤ d then binom (d.toNat + 5) 5
  else if i = 5 ∧ d ≤ -6 then binom ((-d - 1).toNat) 5
  else 0

private def decEqExp6 (α β : Exp6) : Decidable (α = β) :=
  if h : α 0 = β 0 ∧ α 1 = β 1 ∧ α 2 = β 2 ∧ α 3 = β 3 ∧ α 4 = β 4 ∧ α 5 = β 5 then
    isTrue (funext (fin6_cases_lem h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2))
  else
    isFalse (fun heq => h ⟨congrFun heq 0, congrFun heq 1, congrFun heq 2,
      congrFun heq 3, congrFun heq 4, congrFun heq 5⟩)

private local instance : DecidableEq Exp6 := decEqExp6

private lemma binom_lt : ∀ (a b : Nat), a < b → binom a b = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => by
    simp only [binom]
    rw [binom_lt a b (by omega), binom_lt a (b + 1) (by omega)]

private lemma binom_self : ∀ (m : Nat), binom m m = 1
  | 0 => rfl
  | m + 1 => by
    simp only [binom]
    rw [binom_self m, binom_lt m (m + 1) (by omega)]

private lemma finSum_single {k : Type} [Field k] :
    ∀ {n : Nat} (j : Fin n) (f : Fin n → k),
      (∀ t : Fin n, t ≠ j → f t = 0) → finSum f = f j
  | 0, j, _, _ => Fin.elim0 j
  | n + 1, j, f, h => by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · rw [finSum]
      have hrest : finSum (fun i : Fin n => f i.succ) = 0 :=
        (finSum_congr (fun i => h i.succ (Fin.succ_ne_zero i))).trans (finSum_zero n)
      rw [hrest, add_zero]
    · rw [finSum]
      have h0 : f 0 = 0 := h 0 (Ne.symm (Fin.succ_ne_zero j'))
      rw [h0, zero_add]
      exact finSum_single j' (fun i => f i.succ) (fun i hi => h i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

private def finNatSum : ∀ {m : Nat}, (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + finNatSum (fun i => f i.succ)

private lemma finNatSum_eq_zero_iff : ∀ {m : Nat} (f : Fin m → Nat),
    finNatSum f = 0 ↔ ∀ i : Fin m, f i = 0
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | m + 1, f => by
    simp only [finNatSum, Nat.add_eq_zero_iff, finNatSum_eq_zero_iff]
    constructor
    · intro ⟨h0, hs⟩ i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact h0
      · exact hs j
    · intro h
      exact ⟨h 0, fun j => h j.succ⟩

private def comps : (m : Nat) → Nat → List (Fin m → Nat)
  | 0, 0 => [fun i => Fin.elim0 i]
  | 0, _ + 1 => []
  | _ + 1, 0 => [fun _ => 0]
  | m + 1, n + 1 =>
    (comps m (n + 1)).map (fun f i => if h : i.val = 0 then 0 else f ⟨i.val - 1, by omega⟩) ++
    (comps (m + 1) n).map (fun f i => if i.val = 0 then f 0 + 1 else f i)

private lemma comps_length : ∀ (m n : Nat), (comps (m + 1) n).length = binom (n + m) m
  | 0, 0 => by simp [comps, binom]
  | 0, n + 1 => by
    rw [comps, List.length_append, List.length_map, List.length_map]
    have h0 : (comps 0 (n + 1)).length = 0 := by simp [comps]
    rw [h0, Nat.zero_add]
    have ih := comps_length 0 n
    simp only [Nat.add_zero, binom] at ih ⊢
    exact ih
  | m + 1, 0 => by
    rw [comps, List.length_singleton, Nat.zero_add]
    exact (binom_self (m + 1)).symm
  | m + 1, n + 1 => by
    rw [comps, List.length_append, List.length_map, List.length_map]
    rw [comps_length m (n + 1), comps_length (m + 1) n]
    have h1 : n + 1 + (m + 1) = (n + 1 + m) + 1 := by omega
    have h2 : n + (m + 1) = n + 1 + m := by omega
    rw [h1, h2, binom]

private lemma comps_inj : ∀ (m n : Nat) (i j : Fin (comps m n).length),
    (comps m n)[i] = (comps m n)[j] → i = j
  | 0, 0, i, j, _ => Fin.ext (by have := i.isLt; have := j.isLt; simp only [comps, List.length_singleton] at *; omega)
  | 0, _ + 1, i, _, _ => absurd i.isLt (by simp [comps])
  | _ + 1, 0, i, j, _ => Fin.ext (by have := i.isLt; have := j.isLt; simp only [comps, List.length_singleton] at *; omega)
  | m + 1, n + 1, i, j, heq => by
    let L1 := (comps m (n + 1)).map (fun f (t : Fin (m + 1)) => if h : t.val = 0 then 0 else f ⟨t.val - 1, by omega⟩)
    let L2 := (comps (m + 1) n).map (fun f (t : Fin (m + 1)) => if t.val = 0 then f 0 + 1 else f t)
    have hL : comps (m + 1) (n + 1) = L1 ++ L2 := by rw [comps]
    have hlen_eq : (comps (m + 1) (n + 1)).length = L1.length + L2.length := by
      rw [hL, List.length_append]
    have hi_lt : i.val < (L1 ++ L2).length := by rw [List.length_append, ← hlen_eq]; exact i.isLt
    have hj_lt : j.val < (L1 ++ L2).length := by rw [List.length_append, ← hlen_eq]; exact j.isLt
    have hval : (L1 ++ L2)[i.val]'hi_lt = (L1 ++ L2)[j.val]'hj_lt := by
      have h1 : (comps (m + 1) (n + 1))[i.val]'i.isLt = (L1 ++ L2)[i.val]'hi_lt := by
        congr 1
      have h2 : (comps (m + 1) (n + 1))[j.val]'j.isLt = (L1 ++ L2)[j.val]'hj_lt := by
        congr 1
      exact h1.symm.trans (heq.trans h2)
    by_cases hi : i.val < L1.length <;> by_cases hj : j.val < L1.length
    · rw [List.getElem_append_left hi, List.getElem_append_left hj] at hval
      simp only [L1, List.getElem_map] at hval
      have hi1 : i.val < (comps m (n + 1)).length := by simpa [L1] using hi
      have hj1 : j.val < (comps m (n + 1)).length := by simpa [L1] using hj
      have hf : (comps m (n + 1))[i.val]'hi1 = (comps m (n + 1))[j.val]'hj1 := by
        funext t
        have ht := congrFun hval t.succ
        have hne : t.succ.val ≠ 0 := Nat.succ_ne_zero t.val
        simp only [hne, ↓reduceDIte] at ht
        have heq_t : (⟨t.succ.val - 1, by omega⟩ : Fin m) = t := Fin.ext (by simp [Fin.val_succ])
        simpa [heq_t] using ht
      have hij : (⟨i.val, hi1⟩ : Fin (comps m (n + 1)).length) = ⟨j.val, hj1⟩ :=
        comps_inj m (n + 1) ⟨i.val, hi1⟩ ⟨j.val, hj1⟩ hf
      have hveq : i.val = j.val := congrArg (@Fin.val (comps m (n + 1)).length) hij
      exact Fin.ext hveq
    · rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)] at hval
      simp only [L1, L2, List.getElem_map] at hval
      have h0 := congrFun hval 0
      simp only [Fin.val_zero, ↓reduceDIte, ↓reduceIte] at h0
      omega
    · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj] at hval
      simp only [L1, L2, List.getElem_map] at hval
      have h0 := congrFun hval 0
      simp only [Fin.val_zero, ↓reduceDIte, ↓reduceIte] at h0
      omega
    · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_right (Nat.le_of_not_lt hj)] at hval
      simp only [L2, List.getElem_map] at hval
      have hL2 : L2.length = (comps (m + 1) n).length := List.length_map _
      have hi2 : i.val - L1.length < (comps (m + 1) n).length := by have := i.isLt; omega
      have hj2 : j.val - L1.length < (comps (m + 1) n).length := by have := j.isLt; omega
      have hf : (comps (m + 1) n)[i.val - L1.length]'hi2 = (comps (m + 1) n)[j.val - L1.length]'hj2 := by
        funext t
        have ht := congrFun hval t
        by_cases ht0 : t.val = 0
        · simp only [ht0, ↓reduceIte] at ht
          have ht_eq : t = 0 := Fin.ext ht0
          rw [ht_eq]; omega
        · simp only [ht0, ↓reduceIte] at ht; exact ht
      have hij := comps_inj (m + 1) n ⟨i.val - L1.length, hi2⟩ ⟨j.val - L1.length, hj2⟩ hf
      have hval_eq : i.val - L1.length = j.val - L1.length := congrArg Fin.val hij
      exact Fin.ext (by omega)

private lemma mem_comps_iff : ∀ (m n : Nat) (f : Fin m → Nat),
    f ∈ comps m n ↔ finNatSum f = n
  | 0, 0, f => by
    simp only [comps, List.mem_singleton, finNatSum]
    exact ⟨fun _ => trivial, fun _ => funext (fun i => Fin.elim0 i)⟩
  | 0, n + 1, f => by
    simp only [comps, List.not_mem_nil, finNatSum]
    exact ⟨False.elim, fun h => by omega⟩
  | m + 1, 0, f => by
    simp only [comps, List.mem_singleton, finNatSum_eq_zero_iff]
    exact ⟨fun h i => by rw [h], fun h => funext h⟩
  | m + 1, n + 1, f => by
    rw [comps]
    simp only [List.mem_append, List.mem_map]
    constructor
    · rintro (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
      · rw [mem_comps_iff m (n + 1) g] at hg
        simp only [finNatSum, Fin.val_zero, ↓reduceDIte, Nat.zero_add]
        have htail : (fun i : Fin m => if h : i.succ.val = 0 then 0 else g ⟨i.succ.val - 1, by omega⟩) = g := by
          funext i
          have hne : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
          simp only [hne, ↓reduceDIte]
          exact congrArg g (Fin.ext (by simp [Fin.val_succ]))
        rw [htail]; exact hg
      · rw [mem_comps_iff (m + 1) n g] at hg
        simp only [finNatSum, Fin.val_zero, ↓reduceIte]
        have htail : (fun i : Fin m => if i.succ.val = 0 then g 0 + 1 else g i.succ) = (fun i => g i.succ) := by
          funext i; have hne : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val; simp only [hne, ↓reduceIte]
        rw [htail]
        simp only [finNatSum] at hg
        omega
    · intro hsum
      simp only [finNatSum] at hsum
      cases h0 : f 0 with
      | zero =>
        left
        refine ⟨fun i => f i.succ, (mem_comps_iff m (n + 1) _).mpr (by omega), ?_⟩
        funext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp only [Fin.val_zero, ↓reduceDIte, h0]
        · have hne : j.succ.val ≠ 0 := Nat.succ_ne_zero j.val
          simp only [hne, ↓reduceDIte]
          exact congrArg f (Fin.ext (by simp [Fin.val_succ]))
      | succ c =>
        right
        let g : Fin (m + 1) → Nat := fun i => if i.val = 0 then c else f i
        have hgsum : finNatSum g = n := by
          simp only [finNatSum, g, Fin.val_zero, ↓reduceIte]
          have htail : (fun i : Fin m => if i.succ.val = 0 then c else f i.succ) = (fun i => f i.succ) := by
            funext i; have hne : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val; simp only [hne, ↓reduceIte]
          rw [htail]; omega
        refine ⟨g, (mem_comps_iff (m + 1) n g).mpr hgsum, ?_⟩
        funext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp only [g, Fin.val_zero, ↓reduceIte, h0]
        · have hne : j.succ.val ≠ 0 := Nat.succ_ne_zero j.val
          simp only [g, hne, ↓reduceIte]

private lemma finNatSum6 (f : Fin 6 → Nat) :
    finNatSum f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [finNatSum]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + 0))))) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5
  omega

private def signPow {k : Type} [Field k] (n : Nat) : k :=
  if n % 2 = 0 then 1 else -1

private lemma signPow_succ {k : Type} [Field k] (n : Nat) :
    signPow (k := k) (n + 1) = -(signPow (k := k) n) := by
  simp only [signPow]
  by_cases h : n % 2 = 0
  · have h1 : ¬ ((n + 1) % 2 = 0) := by omega
    simp only [h, h1, ↓reduceIte]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp only [h, h1, ↓reduceIte, neg_neg]

private lemma signPow_mul_self {k : Type} [Field k] (n : Nat) :
    signPow (k := k) n * signPow (k := k) n = 1 := by
  simp only [signPow]
  split
  · exact one_mul 1
  · rw [neg_mul, mul_neg, neg_neg, one_mul]

private lemma altSum_eq_finSum_signPow {k : Type} [Field k] :
    ∀ {m : Nat} (f : Fin m → k), altSum f = finSum (fun i : Fin m => signPow i.val * f i)
  | 0, _ => rfl
  | m + 1, f => by
    rw [altSum, finSum]
    have h0 : signPow (k := k) (0 : Fin (m + 1)).val = 1 := rfl
    rw [h0, one_mul, altSum_eq_finSum_signPow (fun i : Fin m => f i.succ)]
    rw [sub_eq_add_neg, ← finSum_neg]
    congr 1
    refine finSum_congr (fun i => ?_)
    have hv : i.succ.val = i.val + 1 := Fin.val_succ i
    rw [hv, signPow_succ, neg_mul]

private lemma finSum_remove_idx {k : Type} [Field k] :
    ∀ {m : Nat} (p : Fin (m + 1)) (f : Fin (m + 1) → k),
      finSum f = f p + finSum (fun i : Fin m => f (dropIdx p i))
  | 0, p, f => by
    have hp : p = 0 := Fin.ext (by have := p.isLt; omega)
    subst hp
    simp only [finSum, add_zero]
  | m + 1, p, f => by
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨p', rfl⟩
    · rw [finSum]
      exact congrArg (f 0 + ·) (finSum_congr (fun i => by congr 1))
    · rw [finSum, finSum_remove_idx p' (fun i : Fin (m + 1) => f i.succ)]
      have h0 : dropIdx p'.succ 0 = 0 := by
        simp only [dropIdx, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte]; rfl
      rw [finSum, h0]
      have htail : (fun i : Fin m => f (dropIdx p'.succ i.succ)) =
                   (fun i : Fin m => f (dropIdx p' i).succ) := by
        funext i
        congr 1
        apply Fin.ext
        simp only [dropIdx, Fin.val_succ]
        by_cases h : i.val < p'.val
        · have h1 : i.val + 1 < p'.val + 1 := by omega
          simp only [h, h1, ↓reduceIte]
        · have h1 : ¬ (i.val + 1 < p'.val + 1) := by omega
          simp only [h, h1, ↓reduceIte]
      rw [htail, ← add_assoc, add_comm (f 0) (f p'.succ), add_assoc]

private def firstNonNeg (α : Exp6) : Option (Fin 6) :=
  if 0 ≤ α 0 then some 0
  else if 0 ≤ α 1 then some 1
  else if 0 ≤ α 2 then some 2
  else if 0 ≤ α 3 then some 3
  else if 0 ≤ α 4 then some 4
  else if 0 ≤ α 5 then some 5
  else none

private lemma firstNonNeg_some {α : Exp6} {a : Fin 6} (h : firstNonNeg α = some a) : 0 ≤ α a := by
  simp only [firstNonNeg] at h
  by_cases h0 : 0 ≤ α 0
  · simp only [h0, ↓reduceIte, Option.some.injEq] at h; rw [← h]; exact h0
  · simp only [h0, ↓reduceIte] at h
    by_cases h1 : 0 ≤ α 1
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h; rw [← h]; exact h1
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : 0 ≤ α 2
      · simp only [h2, ↓reduceIte, Option.some.injEq] at h; rw [← h]; exact h2
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : 0 ≤ α 3
        · simp only [h3, ↓reduceIte, Option.some.injEq] at h; rw [← h]; exact h3
        · simp only [h3, ↓reduceIte] at h
          by_cases h4 : 0 ≤ α 4
          · simp only [h4, ↓reduceIte, Option.some.injEq] at h; rw [← h]; exact h4
          · simp only [h4, ↓reduceIte] at h
            by_cases h5 : 0 ≤ α 5
            · simp only [h5, ↓reduceIte, Option.some.injEq] at h; rw [← h]; exact h5
            · simp only [h5, ↓reduceIte] at h; cases h

private lemma firstNonNeg_none {α : Exp6} (h : firstNonNeg α = none) : ∀ a : Fin 6, α a < 0 := by
  simp only [firstNonNeg] at h
  by_cases h0 : 0 ≤ α 0
  · simp only [h0, ↓reduceIte] at h; cases h
  · simp only [h0, ↓reduceIte] at h
    by_cases h1 : 0 ≤ α 1
    · simp only [h1, ↓reduceIte] at h; cases h
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : 0 ≤ α 2
      · simp only [h2, ↓reduceIte] at h; cases h
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : 0 ≤ α 3
        · simp only [h3, ↓reduceIte] at h; cases h
        · simp only [h3, ↓reduceIte] at h
          by_cases h4 : 0 ≤ α 4
          · simp only [h4, ↓reduceIte] at h; cases h
          · simp only [h4, ↓reduceIte] at h
            by_cases h5 : 0 ≤ α 5
            · simp only [h5, ↓reduceIte] at h; cases h
            · exact fin6_cases_lem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private def countLtAux {q : Nat} (s : Simplex q) (a : Fin 6) : ∀ (k : Nat), k ≤ q + 1 → Nat
  | 0, _ => 0
  | k + 1, hk =>
    countLtAux s a k (by omega) + if (s.verts ⟨k, by omega⟩).val < a.val then 1 else 0

private def countLt {q : Nat} (s : Simplex q) (a : Fin 6) : Nat :=
  countLtAux s a (q + 1) (Nat.le_refl _)

private lemma countLtAux_le {q : Nat} (s : Simplex q) (a : Fin 6) :
    ∀ (k : Nat) (hk : k ≤ q + 1), countLtAux s a k hk ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    simp only [countLtAux]
    have ih := countLtAux_le s a k (by omega)
    split <;> omega

private lemma countLt_le {q : Nat} (s : Simplex q) (a : Fin 6) : countLt s a ≤ q + 1 :=
  countLtAux_le s a (q + 1) (Nat.le_refl _)

private lemma countLtAux_lt_of_lt {q : Nat} (s : Simplex q) (a : Fin 6) :
    ∀ (k : Nat) (hk : k ≤ q + 1),
      (∀ i : Fin (q + 1), i.val < k → (s.verts i).val < a.val) → countLtAux s a k hk = k
  | 0, _, _ => rfl
  | k + 1, hk, hall => by
    simp only [countLtAux]
    have hlt : (s.verts ⟨k, by omega⟩).val < a.val := hall ⟨k, by omega⟩ (by dsimp; omega)
    rw [if_pos hlt, countLtAux_lt_of_lt s a k (by omega) (fun i hi => hall i (by omega))]

private lemma countLtAux_ge_eq {q : Nat} (s : Simplex q) (a : Fin 6) :
    ∀ (k : Nat) (hk : k ≤ q + 1) (j : Nat) (_hj : j ≤ k),
      (∀ i : Fin (q + 1), i.val < j → (s.verts i).val < a.val) →
      (∀ i : Fin (q + 1), j ≤ i.val → a.val ≤ (s.verts i).val) →
      countLtAux s a k hk = j
  | k, hk, j, hj, hlt, hge => by
    by_cases hkj : k = j
    · subst hkj; exact countLtAux_lt_of_lt s a k hk hlt
    · cases k with
      | zero => omega
      | succ k' =>
        simp only [countLtAux]
        have hnot : ¬ ((s.verts ⟨k', by omega⟩).val < a.val) := by
          have := hge ⟨k', by omega⟩ (by dsimp; omega); omega
        rw [if_neg hnot, Nat.add_zero]
        exact countLtAux_ge_eq s a k' (by omega) j (by omega) hlt hge

private lemma countLt_spec {q : Nat} (s : Simplex q) (a : Fin 6) :
    (∀ i : Fin (q + 1), i.val < countLt s a → (s.verts i).val < a.val) ∧
    (∀ i : Fin (q + 1), countLt s a ≤ i.val → a.val ≤ (s.verts i).val) := by
  have hex : ∃ j : Nat, j ≤ q + 1 ∧
      (∀ i : Fin (q + 1), i.val < j → (s.verts i).val < a.val) ∧
      (∀ i : Fin (q + 1), j ≤ i.val → a.val ≤ (s.verts i).val) := by
    suffices haux : ∀ (m : Nat), m ≤ q + 1 →
        ∃ j : Nat, j ≤ m ∧
          (∀ i : Fin (q + 1), i.val < j → (s.verts i).val < a.val) ∧
          (∀ i : Fin (q + 1), j ≤ i.val → i.val < m → a.val ≤ (s.verts i).val) by
      obtain ⟨j, hj, h1, h2⟩ := haux (q + 1) (Nat.le_refl _)
      exact ⟨j, hj, h1, fun i hi => h2 i hi i.isLt⟩
    intro m
    induction m with
    | zero => intro _; exact ⟨0, Nat.le_refl 0, fun _ h => by omega, fun _ _ h => by omega⟩
    | succ m ih =>
      intro hm
      by_cases hlast : (s.verts ⟨m, by omega⟩).val < a.val
      · refine ⟨m + 1, Nat.le_refl _, fun i hi => ?_, fun _ h1 h2 => by omega⟩
        by_cases him : i.val = m
        · have heq : i = ⟨m, by omega⟩ := Fin.ext him; rw [heq]; exact hlast
        · have hsm := s.strictMono i ⟨m, by omega⟩ (by dsimp; omega); omega
      · obtain ⟨j, hj, h1, h2⟩ := ih (by omega)
        refine ⟨j, by omega, h1, fun i hi1 hi2 => ?_⟩
        by_cases him : i.val = m
        · have heq : i = ⟨m, by omega⟩ := Fin.ext him; rw [heq]; omega
        · exact h2 i hi1 (by omega)
  obtain ⟨j, hj, h1, h2⟩ := hex
  have heq : countLt s a = j := countLtAux_ge_eq s a (q + 1) (Nat.le_refl _) j hj h1 h2
  rw [heq]
  exact ⟨h1, h2⟩

private lemma hasVert_iff_countLt {q : Nat} (s : Simplex q) (a : Fin 6) :
    s.hasVert a ↔ ∃ h : countLt s a < q + 1, s.verts ⟨countLt s a, h⟩ = a := by
  have ⟨hlt, hge⟩ := countLt_spec s a
  constructor
  · rintro ⟨i, hi⟩
    have hle : countLt s a ≤ i.val := by
      by_cases h : countLt s a ≤ i.val
      · exact h
      · have := hlt i (by omega); rw [hi] at this; omega
    have hlt_q : countLt s a < q + 1 := by omega
    refine ⟨hlt_q, ?_⟩
    by_cases heq : countLt s a = i.val
    · have : (⟨countLt s a, hlt_q⟩ : Fin (q + 1)) = i := Fin.ext heq
      rw [this, hi]
    · have hsm := s.strictMono ⟨countLt s a, hlt_q⟩ i (by dsimp; omega)
      have hge0 := hge ⟨countLt s a, hlt_q⟩ (Nat.le_refl _)
      rw [hi] at hsm; omega
  · rintro ⟨h, heq⟩
    exact ⟨⟨countLt s a, h⟩, heq⟩

private def hasVertDec {q : Nat} (s : Simplex q) (a : Fin 6) : Decidable (s.hasVert a) :=
  if h : countLt s a < q + 1 then
    if heq : s.verts ⟨countLt s a, h⟩ = a then
      isTrue ((hasVert_iff_countLt s a).mpr ⟨h, heq⟩)
    else
      isFalse (fun hv => by obtain ⟨_, h'⟩ := (hasVert_iff_countLt s a).mp hv; exact heq h')
  else
    isFalse (fun hv => by obtain ⟨h', _⟩ := (hasVert_iff_countLt s a).mp hv; exact h h')

private local instance {q : Nat} (s : Simplex q) (a : Fin 6) : Decidable (s.hasVert a) :=
  hasVertDec s a

private def insertVert {q : Nat} (s : Simplex q) (a : Fin 6) (hnot : ¬ s.hasVert a) :
    Simplex (q + 1) where
  verts i :=
    if h1 : i.val < countLt s a then s.verts ⟨i.val, by have := countLt_le s a; omega⟩
    else if h2 : i.val = countLt s a then a
    else s.verts ⟨i.val - 1, by omega⟩
  strictMono i j hij := by
    have ⟨hlt, hge⟩ := countLt_spec s a
    have hgt : ∀ t : Fin (q + 1), countLt s a ≤ t.val → a.val < (s.verts t).val := by
      intro t ht
      have h1 := hge t ht
      have hne : s.verts t ≠ a := fun heq => hnot ⟨t, heq⟩
      have hne' : (s.verts t).val ≠ a.val := fun hv => hne (Fin.ext hv)
      omega
    by_cases hi1 : i.val < countLt s a
    · rw [dif_pos hi1]
      by_cases hj1 : j.val < countLt s a
      · rw [dif_pos hj1]; exact s.strictMono _ _ hij
      · rw [dif_neg hj1]
        by_cases hj2 : j.val = countLt s a
        · rw [dif_pos hj2]
          exact hlt ⟨i.val, by have := countLt_le s a; omega⟩ hi1
        · rw [dif_neg hj2]
          have h1 := hlt ⟨i.val, by have := countLt_le s a; omega⟩ hi1
          have h2 := hgt ⟨j.val - 1, by omega⟩ (by dsimp; omega)
          omega
    · rw [dif_neg hi1]
      by_cases hi2 : i.val = countLt s a
      · have hj1 : ¬ (j.val < countLt s a) := by omega
        have hj2 : ¬ (j.val = countLt s a) := by omega
        rw [dif_pos hi2, dif_neg hj1, dif_neg hj2]
        exact hgt ⟨j.val - 1, by omega⟩ (by dsimp; omega)
      · have hj1 : ¬ (j.val < countLt s a) := by omega
        have hj2 : ¬ (j.val = countLt s a) := by omega
        rw [dif_neg hi2, dif_neg hj1, dif_neg hj2]
        exact s.strictMono _ _ (by dsimp; omega)

private lemma insertVert_hasVert {q : Nat} (s : Simplex q) (a : Fin 6) (hnot : ¬ s.hasVert a)
    (b : Fin 6) (hb : (insertVert s a hnot).hasVert b) (hne : b ≠ a) : s.hasVert b := by
  obtain ⟨i, hi⟩ := hb
  simp only [insertVert] at hi
  by_cases h1 : i.val < countLt s a
  · simp only [h1, ↓reduceDIte] at hi; exact ⟨_, hi⟩
  · by_cases h2 : i.val = countLt s a
    · rw [dif_neg h1, dif_pos h2] at hi; exact absurd hi.symm hne
    · rw [dif_neg h1, dif_neg h2] at hi; exact ⟨_, hi⟩

private lemma insertVert_face_self {q : Nat} (s : Simplex q) (a : Fin 6) (hnot : ¬ s.hasVert a) :
    (insertVert s a hnot).face ⟨countLt s a, by have := countLt_le s a; omega⟩ = s := by
  apply simplex_ext; funext i
  simp only [Simplex.face, insertVert]
  by_cases hi : i.val < countLt s a
  · simp only [hi, ↓reduceIte, ↓reduceDIte]
  · have h1 : ¬ (i.val + 1 < countLt s a) := by omega
    have h2 : ¬ (i.val + 1 = countLt s a) := by omega
    simp only [hi, ↓reduceIte]
    rw [dif_neg h1, dif_neg h2]
    exact congrArg s.verts (Fin.ext rfl)

private lemma countLt_face_of_not_hasVert {q : Nat} (s : Simplex (q + 1)) (a : Fin 6)
    (j : Fin (q + 2)) :
    countLt (s.face j) a = if j.val < countLt s a then countLt s a - 1 else countLt s a := by
  have ⟨hlt, hge⟩ := countLt_spec s a
  by_cases hj : j.val < countLt s a
  · rw [if_pos hj]
    exact countLtAux_ge_eq (s.face j) a (q + 1) (Nat.le_refl _) (countLt s a - 1)
      (by have := countLt_le s a; omega)
      (fun i hi => by
        simp only [Simplex.face]
        by_cases hij : i.val < j.val
        · simp only [hij, ↓reduceIte]; exact hlt _ (by dsimp; omega)
        · simp only [hij, ↓reduceIte]; exact hlt _ (by dsimp; omega))
      (fun i hi => by
        simp only [Simplex.face]
        have hnot_ij : ¬ (i.val < j.val) := by omega
        simp only [hnot_ij, ↓reduceIte]; exact hge _ (by dsimp; omega))
  · rw [if_neg hj]
    exact countLtAux_ge_eq (s.face j) a (q + 1) (Nat.le_refl _) (countLt s a)
      (by omega)
      (fun i hi => by
        simp only [Simplex.face]
        have hij : i.val < j.val := by omega
        simp only [hij, ↓reduceIte]; exact hlt _ hi)
      (fun i hi => by
        simp only [Simplex.face]
        by_cases hij : i.val < j.val
        · simp only [hij, ↓reduceIte]; exact hge _ hi
        · simp only [hij, ↓reduceIte]; exact hge _ (by dsimp; omega))

private lemma face_not_hasVert {q : Nat} (s : Simplex (q + 1)) (a : Fin 6)
    (hnot : ¬ s.hasVert a) (j : Fin (q + 2)) : ¬ (s.face j).hasVert a := by
  rintro ⟨i, hi⟩
  simp only [Simplex.face] at hi
  exact hnot ⟨_, hi⟩

private lemma insertVert_face_dropIdx {q : Nat} (s : Simplex (q + 1)) (a : Fin 6)
    (hnot : ¬ s.hasVert a) (i : Fin (q + 2)) :
    (insertVert s a hnot).face (dropIdx ⟨countLt s a, by have := countLt_le s a; omega⟩ i) =
      insertVert (s.face i) a (face_not_hasVert s a hnot i) := by
  apply simplex_ext; funext t
  have hcl := countLt_face_of_not_hasVert s a i
  have hdrop : (dropIdx ⟨countLt s a, by have := countLt_le s a; omega⟩ i).val =
      if i.val < countLt s a then i.val else i.val + 1 := by
    simp only [dropIdx]; by_cases h : i.val < countLt s a <;> simp [h]
  change (insertVert s a hnot).verts
      (if t.val < (dropIdx ⟨countLt s a, by have := countLt_le s a; omega⟩ i).val
       then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩) =
    (insertVert (s.face i) a (face_not_hasVert s a hnot i)).verts t
  dsimp only [insertVert]
  rw [hdrop]
  by_cases hi : i.val < countLt s a
  · rw [if_pos hi] at hcl ⊢
    by_cases ht1 : t.val < countLt s a - 1
    · have hta : t.val < countLt (s.face i) a := by omega
      by_cases hti : t.val < i.val
      · have ht_lt : t.val < countLt s a := by omega
        rw [if_pos hti, dif_pos ht_lt, dif_pos hta]; dsimp only [Simplex.face]; rw [if_pos hti]
      · have ht_lt : t.val + 1 < countLt s a := by omega
        rw [if_neg hti, dif_pos ht_lt, dif_pos hta]; dsimp only [Simplex.face]; rw [if_neg hti]
    · by_cases ht2 : t.val = countLt s a - 1
      · have hta1 : ¬ (t.val < countLt (s.face i) a) := by omega
        have hta2 : t.val = countLt (s.face i) a := by omega
        have hti : ¬ (t.val < i.val) := by omega
        have ht_nlt : ¬ (t.val + 1 < countLt s a) := by omega
        have ht_eq : t.val + 1 = countLt s a := by omega
        rw [if_neg hti, dif_neg ht_nlt, dif_pos ht_eq, dif_neg hta1, dif_pos hta2]
      · have hta1 : ¬ (t.val < countLt (s.face i) a) := by omega
        have hta2 : ¬ (t.val = countLt (s.face i) a) := by omega
        have hti : ¬ (t.val < i.val) := by omega
        have hti' : ¬ (t.val - 1 < i.val) := by omega
        have ht_nlt : ¬ (t.val + 1 < countLt s a) := by omega
        have ht_neq : ¬ (t.val + 1 = countLt s a) := by omega
        rw [if_neg hti, dif_neg ht_nlt, dif_neg ht_neq, dif_neg hta1, dif_neg hta2]
        dsimp only [Simplex.face]
        rw [if_neg hti']
        exact congrArg s.verts (Fin.ext (by dsimp; omega))
  · rw [if_neg hi] at hcl ⊢
    by_cases ht1 : t.val < countLt s a
    · have hta : t.val < countLt (s.face i) a := by omega
      have hti : t.val < i.val := by omega
      have hti' : t.val < i.val + 1 := by omega
      rw [if_pos hti', dif_pos ht1, dif_pos hta]
      dsimp only [Simplex.face]
      rw [if_pos hti]
    · by_cases ht2 : t.val = countLt s a
      · have hta1 : ¬ (t.val < countLt (s.face i) a) := by omega
        have hta2 : t.val = countLt (s.face i) a := by omega
        have hti' : t.val < i.val + 1 := by omega
        rw [if_pos hti', dif_neg ht1, dif_pos ht2, dif_neg hta1, dif_pos hta2]
      · have hta1 : ¬ (t.val < countLt (s.face i) a) := by omega
        have hta2 : ¬ (t.val = countLt (s.face i) a) := by omega
        by_cases hti : t.val - 1 < i.val
        · have hti' : t.val < i.val + 1 := by omega
          rw [if_pos hti', dif_neg ht1, dif_neg ht2, dif_neg hta1, dif_neg hta2]
          dsimp only [Simplex.face]; rw [if_pos hti]
        · have hti' : ¬ (t.val < i.val + 1) := by omega
          have ht_nlt : ¬ (t.val + 1 < countLt s a) := by omega
          have ht_neq : ¬ (t.val + 1 = countLt s a) := by omega
          rw [if_neg hti', dif_neg ht_nlt, dif_neg ht_neq, dif_neg hta1, dif_neg hta2]
          dsimp only [Simplex.face]; rw [if_neg hti]
          exact congrArg s.verts (Fin.ext (by dsimp; omega))

private lemma face_hasVert_of_ne {q : Nat} (s : Simplex (q + 1)) (a : Fin 6)
    (j₀ j : Fin (q + 2)) (hj₀ : s.verts j₀ = a) (hne : j ≠ j₀) : (s.face j).hasVert a := by
  by_cases hlt : j₀.val < j.val
  · refine ⟨⟨j₀.val, by omega⟩, ?_⟩
    simp only [Simplex.face, hlt, ↓reduceIte]; exact hj₀
  · refine ⟨⟨j₀.val - 1, by omega⟩, ?_⟩
    have hnot : ¬ (j₀.val - 1 < j.val) := by
      have : j.val ≠ j₀.val := fun h => hne (Fin.ext h); omega
    simp only [Simplex.face, hnot, ↓reduceIte]
    have heq : (⟨j₀.val - 1 + 1, by omega⟩ : Fin (q + 2)) = j₀ := Fin.ext (by dsimp; omega)
    rw [heq]; exact hj₀

private lemma face_self_not_hasVert {q : Nat} (s : Simplex (q + 1)) (a : Fin 6)
    (j₀ : Fin (q + 2)) (hj₀ : s.verts j₀ = a) : ¬ (s.face j₀).hasVert a := by
  rintro ⟨i, hi⟩
  simp only [Simplex.face] at hi
  by_cases hij : i.val < j₀.val
  · simp only [hij, ↓reduceIte] at hi
    have hsm := s.strictMono ⟨i.val, by omega⟩ j₀ hij
    rw [hi, hj₀] at hsm; omega
  · simp only [hij, ↓reduceIte] at hi
    have hsm := s.strictMono j₀ ⟨i.val + 1, by omega⟩ (by dsimp; omega)
    rw [hi, hj₀] at hsm; omega

private lemma countLt_face_self {q : Nat} (s : Simplex (q + 1)) (a : Fin 6)
    (j₀ : Fin (q + 2)) (hj₀ : s.verts j₀ = a) : countLt (s.face j₀) a = j₀.val := by
  exact countLtAux_ge_eq (s.face j₀) a (q + 1) (Nat.le_refl _) j₀.val (by omega)
    (fun i hi => by
      simp only [Simplex.face, hi, ↓reduceIte]
      have hsm := s.strictMono ⟨i.val, by omega⟩ j₀ hi
      rw [hj₀] at hsm; exact hsm)
    (fun i hi => by
      have hnot : ¬ (i.val < j₀.val) := by omega
      simp only [Simplex.face, hnot, ↓reduceIte]
      have hsm := s.strictMono j₀ ⟨i.val + 1, by omega⟩ (by dsimp; omega)
      rw [hj₀] at hsm; omega)

private lemma insertVert_face_eq_self {q : Nat} (s : Simplex (q + 1)) (a : Fin 6)
    (j₀ : Fin (q + 2)) (hj₀ : s.verts j₀ = a) :
    insertVert (s.face j₀) a (face_self_not_hasVert s a j₀ hj₀) = s := by
  apply simplex_ext; funext i
  have hcl := countLt_face_self s a j₀ hj₀
  dsimp only [insertVert]
  by_cases h1 : i.val < j₀.val
  · have h1' : i.val < countLt (s.face j₀) a := by omega
    rw [dif_pos h1']; dsimp only [Simplex.face]; rw [if_pos h1]
  · by_cases h2 : i.val = j₀.val
    · have h1' : ¬ (i.val < countLt (s.face j₀) a) := by omega
      have h2' : i.val = countLt (s.face j₀) a := by omega
      rw [dif_neg h1', dif_pos h2']
      have heq : i = j₀ := Fin.ext h2
      rw [heq, hj₀]
    · have h1' : ¬ (i.val < countLt (s.face j₀) a) := by omega
      have h2' : ¬ (i.val = countLt (s.face j₀) a) := by omega
      have h3 : ¬ (i.val - 1 < j₀.val) := by omega
      rw [dif_neg h1', dif_neg h2']; dsimp only [Simplex.face]; rw [if_neg h3]
      exact congrArg s.verts (Fin.ext (by dsimp; omega))

private def coneH {k : Type} [Field k] {q : Nat} (c : Simplex (q + 1) → Exp6 → k) :
    Simplex q → Exp6 → k :=
  fun s α =>
    match firstNonNeg α with
    | none => 0
    | some a₀ =>
      if hnot : ¬ s.hasVert a₀ then
        signPow (countLt s a₀) * c (insertVert s a₀ hnot) α
      else 0

private lemma isOP5_coneH {k : Type} [Field k] {d : Int} {q : Nat}
    (c : Simplex (q + 1) → Exp6 → k) (hc : ∀ s : Simplex (q + 1), IsOP5 k d s (c s))
    (s : Simplex q) : IsOP5 k d s (coneH c s) := by
  have hL : ∀ a : Fin 6, ∃ L : List Exp6,
      ∀ α : Exp6, (if hnot : ¬ s.hasVert a then
        signPow (k := k) (countLt s a) * c (insertVert s a hnot) α else 0) ≠ 0 → α ∈ L := by
    intro a
    by_cases hnot : ¬ s.hasVert a
    · obtain ⟨L, hL⟩ := (hc (insertVert s a hnot)).1
      refine ⟨L, fun α hne => hL α ?_⟩
      rw [dif_pos hnot] at hne
      intro h0; rw [h0, mul_zero] at hne; exact hne rfl
    · refine ⟨[], fun α hne => ?_⟩
      rw [dif_neg hnot] at hne; exact absurd rfl hne
  obtain ⟨L0, hL0⟩ := hL 0
  obtain ⟨L1, hL1⟩ := hL 1
  obtain ⟨L2, hL2⟩ := hL 2
  obtain ⟨L3, hL3⟩ := hL 3
  obtain ⟨L4, hL4⟩ := hL 4
  obtain ⟨L5, hL5⟩ := hL 5
  refine ⟨⟨L0 ++ L1 ++ L2 ++ L3 ++ L4 ++ L5, fun α hne => ?_⟩, fun α hne => ?_, fun α hne b hb => ?_⟩
  · simp only [coneH] at hne
    cases hf : firstNonNeg α with
    | none => rw [hf] at hne; exact absurd rfl hne
    | some a₀ =>
      rw [hf] at hne
      have hall : ∀ a : Fin 6,
          (if hnot : ¬ s.hasVert a then signPow (k := k) (countLt s a) * c (insertVert s a hnot) α else 0) ≠ 0 →
          α ∈ L0 ++ L1 ++ L2 ++ L3 ++ L4 ++ L5 :=
        fin6_cases_lem
          (fun h => by simp only [List.mem_append]; left; left; left; left; left; exact hL0 α h)
          (fun h => by simp only [List.mem_append]; left; left; left; left; right; exact hL1 α h)
          (fun h => by simp only [List.mem_append]; left; left; left; right; exact hL2 α h)
          (fun h => by simp only [List.mem_append]; left; left; right; exact hL3 α h)
          (fun h => by simp only [List.mem_append]; left; right; exact hL4 α h)
          (fun h => by simp only [List.mem_append]; right; exact hL5 α h)
      exact hall a₀ hne
  · simp only [coneH] at hne
    cases hf : firstNonNeg α with
    | none => rw [hf] at hne; exact absurd rfl hne
    | some a₀ =>
      rw [hf] at hne; dsimp only at hne
      by_cases hnot : ¬ s.hasVert a₀
      · rw [dif_pos hnot] at hne
        exact (hc (insertVert s a₀ hnot)).2.1 α (fun h0 => hne (by rw [h0, mul_zero]))
      · rw [dif_neg hnot] at hne; exact absurd rfl hne
  · simp only [coneH] at hne
    cases hf : firstNonNeg α with
    | none => rw [hf] at hne; exact absurd rfl hne
    | some a₀ =>
      rw [hf] at hne; dsimp only at hne
      by_cases hnot : ¬ s.hasVert a₀
      · rw [dif_pos hnot] at hne
        have ha₀ := firstNonNeg_some hf
        have hne_ba : b ≠ a₀ := fun heq => by rw [heq] at hb; omega
        have hbv := (hc (insertVert s a₀ hnot)).2.2 α (fun h0 => hne (by rw [h0, mul_zero])) b hb
        exact insertVert_hasVert s a₀ hnot b hbv hne_ba
      · rw [dif_neg hnot] at hne; exact absurd rfl hne

private lemma cechDiff1_coneH_of_firstNonNeg {k : Type} [Field k] {q : Nat}
    (c : Simplex (q + 1) → Exp6 → k)
    (hcoc : ∀ s : Simplex (q + 2), ∀ α : Exp6, cechDiff1 c s α = 0)
    (s : Simplex (q + 1)) (α : Exp6) (a₀ : Fin 6) (hf : firstNonNeg α = some a₀) :
    cechDiff1 (coneH c) s α = c s α := by
  simp only [cechDiff1, altSum_eq_finSum_signPow]
  by_cases hv : s.hasVert a₀
  · obtain ⟨j₀, hj₀⟩ := hv
    rw [finSum_remove_idx j₀]
    have hrest : finSum (fun i : Fin (q + 1) =>
        signPow (dropIdx j₀ i).val * coneH c (s.face (dropIdx j₀ i)) α) = 0 := by
      refine (finSum_congr (fun i => ?_)).trans (finSum_zero (q + 1))
      have hne : dropIdx j₀ i ≠ j₀ := by
        intro heq
        have hv' := congrArg Fin.val heq
        simp only [dropIdx] at hv'
        by_cases h : i.val < j₀.val <;> simp only [h, ↓reduceIte] at hv' <;> omega
      have hhas := face_hasVert_of_ne s a₀ j₀ (dropIdx j₀ i) hj₀ hne
      simp only [coneH, hf]
      have hnot : ¬ ¬ (s.face (dropIdx j₀ i)).hasVert a₀ := fun h => h hhas
      rw [dif_neg hnot, mul_zero]
    rw [hrest, add_zero]
    simp only [coneH, hf]
    have hnot := face_self_not_hasVert s a₀ j₀ hj₀
    rw [dif_pos hnot, countLt_face_self s a₀ j₀ hj₀, insertVert_face_eq_self s a₀ j₀ hj₀]
    rw [← mul_assoc, signPow_mul_self, one_mul]
  · let s' : Simplex (q + 2) := insertVert s a₀ hv
    have h0 := hcoc s' α
    simp only [cechDiff1, altSum_eq_finSum_signPow] at h0
    let pos : Fin (q + 3) := ⟨countLt s a₀, by have := countLt_le s a₀; omega⟩
    rw [finSum_remove_idx pos] at h0
    have hface_pos : s'.face pos = s := insertVert_face_self s a₀ hv
    rw [hface_pos] at h0
    have hsum_eq : finSum (fun i : Fin (q + 2) => signPow (dropIdx pos i).val * c (s'.face (dropIdx pos i)) α) =
        -(signPow pos.val * finSum (fun i : Fin (q + 2) => signPow i.val * coneH c (s.face i) α)) := by
      rw [← finSum_mul_left, ← finSum_neg]
      refine finSum_congr (fun i => ?_)
      have hnot_i := face_not_hasVert s a₀ hv i
      simp only [coneH, hf]
      rw [dif_pos hnot_i]
      have hfi : s'.face (dropIdx pos i) = insertVert (s.face i) a₀ hnot_i :=
        insertVert_face_dropIdx s a₀ hv i
      rw [hfi]
      have hcl := countLt_face_of_not_hasVert s a₀ i
      have hsign : signPow (k := k) (dropIdx pos i).val =
          -(signPow (k := k) pos.val * (signPow (k := k) i.val * signPow (k := k) (countLt (s.face i) a₀))) := by
        rw [hcl]
        simp only [dropIdx, pos]
        by_cases hi : i.val < countLt s a₀
        · simp only [hi, ↓reduceIte]
          have hpos : signPow (k := k) (countLt s a₀) = -(signPow (k := k) (countLt s a₀ - 1)) := by
            have h : countLt s a₀ = (countLt s a₀ - 1) + 1 := by omega
            exact (congrArg (signPow (k := k)) h).trans (signPow_succ (countLt s a₀ - 1))
          rw [hpos, neg_mul, neg_neg, mul_comm (signPow (countLt s a₀ - 1)),
              mul_assoc, signPow_mul_self, mul_one]
        · simp only [hi, ↓reduceIte]
          rw [signPow_succ, mul_comm (signPow (countLt s a₀)), mul_assoc, signPow_mul_self, mul_one]
      rw [hsign, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    rw [hsum_eq] at h0
    have h1 : signPow (k := k) pos.val * c s α =
        signPow (k := k) pos.val * finSum (fun i : Fin (q + 2) => signPow i.val * coneH c (s.face i) α) := by
      calc signPow pos.val * c s α
          = (signPow pos.val * c s α + -(signPow pos.val * finSum (fun i => signPow i.val * coneH c (s.face i) α))) +
            signPow pos.val * finSum (fun i => signPow i.val * coneH c (s.face i) α) := by
            rw [add_assoc, neg_add_cancel, add_zero]
        _ = 0 + signPow pos.val * finSum (fun i => signPow i.val * coneH c (s.face i) α) := by rw [h0]
        _ = signPow pos.val * finSum (fun i => signPow i.val * coneH c (s.face i) α) := zero_add _
    calc finSum (fun i => signPow i.val * coneH c (s.face i) α)
        = (signPow pos.val * signPow pos.val) * finSum (fun i => signPow i.val * coneH c (s.face i) α) := by
          rw [signPow_mul_self, one_mul]
      _ = signPow pos.val * (signPow pos.val * finSum (fun i => signPow i.val * coneH c (s.face i) α)) := mul_assoc _ _ _
      _ = signPow pos.val * (signPow pos.val * c s α) := by rw [← h1]
      _ = (signPow pos.val * signPow pos.val) * c s α := (mul_assoc _ _ _).symm
      _ = c s α := by rw [signPow_mul_self, one_mul]

private lemma isOP5Coboundary_of_neg_zero {k : Type} [Field k] {d : Int} {q : Nat}
    (c : Simplex (q + 1) → Exp6 → k) (hc : IsOP5Cocycle k d (q + 1) c)
    (hneg : ∀ (s : Simplex (q + 1)) (α : Exp6), (∀ a : Fin 6, α a < 0) → c s α = 0) :
    IsOP5Coboundary k d (q + 1) c := by
  refine ⟨coneH c, isOP5_coneH c hc.1, fun s α => ?_⟩
  cases hf : firstNonNeg α with
  | some a₀ => exact (cechDiff1_coneH_of_firstNonNeg c hc.2 s α a₀ hf).symm
  | none =>
    have h0 : c s α = 0 := hneg s α (firstNonNeg_none hf)
    rw [h0]
    simp only [cechDiff1, altSum_eq_finSum_signPow]
    exact ((finSum_congr (fun j => by simp only [coneH, hf, mul_zero])).trans (finSum_zero _)).symm

private def sTop : Simplex 5 where
  verts i := i
  strictMono _ _ h := h

private lemma simplex5_eq_sTop (s : Simplex 5) : s = sTop := by
  have hge : ∀ i : Fin 6, i.val ≤ (s.verts i).val := by
    intro ⟨v, hv⟩
    induction v with
    | zero => exact Nat.zero_le _
    | succ v ih =>
      have h1 := ih (by omega)
      have h2 := s.strictMono ⟨v, by omega⟩ ⟨v + 1, hv⟩ (by dsimp; omega)
      dsimp at h1 h2 ⊢; omega
  have hle : ∀ i : Fin 6, (s.verts i).val ≤ i.val := by
    intro ⟨v, hv⟩
    have hrev : ∀ t : Nat, t ≤ 5 → (s.verts ⟨5 - t, by omega⟩).val ≤ 5 - t := by
      intro t
      induction t with
      | zero => intro _; have := (s.verts ⟨5, by omega⟩).isLt; omega
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have h2 := s.strictMono ⟨5 - (t + 1), by omega⟩ ⟨5 - t, by omega⟩ (by dsimp; omega)
        omega
    have h := hrev (5 - v) (by omega)
    have heq : (⟨5 - (5 - v), by omega⟩ : Fin 6) = ⟨v, hv⟩ := Fin.ext (by dsimp; omega)
    rw [heq] at h; dsimp at h ⊢; omega
  apply simplex_ext; funext i
  exact Fin.ext (Nat.le_antisymm (hle i) (hge i))

private lemma simplex_lt5_misses {q : Nat} (hq : q < 5) (s : Simplex q) :
    ∃ a : Fin 6, ¬ s.hasVert a := by
  by_cases h0 : s.hasVert 0
  · by_cases h1 : s.hasVert 1
    · by_cases h2 : s.hasVert 2
      · by_cases h3 : s.hasVert 3
        · by_cases h4 : s.hasVert 4
          · by_cases h5 : s.hasVert 5
            · obtain ⟨i0, hi0⟩ := h0
              obtain ⟨i1, hi1⟩ := h1
              obtain ⟨i2, hi2⟩ := h2
              obtain ⟨i3, hi3⟩ := h3
              obtain ⟨i4, hi4⟩ := h4
              obtain ⟨i5, hi5⟩ := h5
              have hlt : ∀ {u v : Fin (q + 1)}, (s.verts u).val < (s.verts v).val → u.val < v.val := by
                intro u v huv
                by_cases h : u.val < v.val
                · exact h
                · by_cases heq : u.val = v.val
                  · have : u = v := Fin.ext heq; rw [this] at huv; omega
                  · have := s.strictMono v u (by omega); omega
              have c01 : i0.val < i1.val := hlt (by rw [hi0, hi1]; decide)
              have c12 : i1.val < i2.val := hlt (by rw [hi1, hi2]; decide)
              have c23 : i2.val < i3.val := hlt (by rw [hi2, hi3]; decide)
              have c34 : i3.val < i4.val := hlt (by rw [hi3, hi4]; decide)
              have c45 : i4.val < i5.val := hlt (by rw [hi4, hi5]; decide)
              have hi5_lt := i5.isLt
              omega
            · exact ⟨5, h5⟩
          · exact ⟨4, h4⟩
        · exact ⟨3, h3⟩
      · exact ⟨2, h2⟩
    · exact ⟨1, h1⟩
  · exact ⟨0, h0⟩

private lemma isOP5Coboundary_sTop_neg_zero {k : Type} [Field k] [DecidableEq k] {d : Int}
    (c : Simplex 5 → Exp6 → k) (hb : IsOP5Coboundary k d 5 c)
    (α : Exp6) (hneg : ∀ a : Fin 6, α a < 0) : c sTop α = 0 := by
  obtain ⟨b, hbOP, hcb⟩ := hb
  rw [hcb sTop α]
  simp only [cechDiff1, altSum_eq_finSum_signPow]
  refine (finSum_congr (fun j => ?_)).trans (finSum_zero 6)
  have hzero : b (sTop.face j) α = 0 := by
    by_cases h : b (sTop.face j) α = 0
    · exact h
    · have hv := (hbOP (sTop.face j)).2.2 α h j (hneg j)
      exact absurd hv (face_self_not_hasVert sTop j j rfl)
  rw [hzero, mul_zero]

private def vert0 (a : Fin 6) : Simplex 0 where
  verts _ := a
  strictMono _ _ h := by omega

private lemma simplex0_eq_vert0 (s : Simplex 0) : s = vert0 (s.verts 0) :=
  simplex_ext (funext (fun i => by have : i = 0 := Fin.ext (by have := i.isLt; omega); rw [this]; rfl))

private def edge1 (a b : Fin 6) (hab : a.val < b.val) : Simplex 1 where
  verts i := if i.val = 0 then a else b
  strictMono i j hij := by
    have hi : i.val = 0 := by have := i.isLt; have := j.isLt; omega
    have hj : j.val ≠ 0 := by omega
    simp only [hi, hj, ↓reduceIte]; exact hab

private lemma isOP5Cocycle_zero_const {k : Type} [Field k] {d : Int}
    (c : Simplex 0 → Exp6 → k) (hc : IsOP5Cocycle k d 0 c) :
    (∀ s₁ s₂ : Simplex 0, ∀ α : Exp6, c s₁ α = c s₂ α) ∧
    (∀ (s : Simplex 0) (α : Exp6), c s α ≠ 0 → ∀ a : Fin 6, 0 ≤ α a) := by
  have hpair : ∀ (a b : Fin 6) (hab : a.val < b.val) (α : Exp6), c (vert0 b) α = c (vert0 a) α := by
    intro a b hab α
    have h0 := hc.2 (edge1 a b hab) α
    simp only [cechDiff1, altSum] at h0
    have hf0 : (edge1 a b hab).face 0 = vert0 b := simplex_ext (funext (fun i => by
      have hi : i.val = 0 := by have := i.isLt; omega
      simp only [Simplex.face, edge1, vert0, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, hi]
      rfl))
    have hf1 : (edge1 a b hab).face (Fin.succ 0) = vert0 a := simplex_ext (funext (fun i => by
      have hi : i.val = 0 := by have := i.isLt; omega
      have hlt : (0 : Nat) < (Fin.succ (0 : Fin 1)).val := by decide
      simp only [Simplex.face, edge1, vert0, hi, hlt, ↓reduceIte]))
    rw [hf0, hf1, sub_zero_k] at h0
    calc c (vert0 b) α = (c (vert0 b) α - c (vert0 a) α) + c (vert0 a) α := by
          rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
      _ = 0 + c (vert0 a) α := by rw [h0]
      _ = c (vert0 a) α := zero_add _
  have hconst : ∀ s₁ s₂ : Simplex 0, ∀ α : Exp6, c s₁ α = c s₂ α := by
    intro s₁ s₂ α
    rw [simplex0_eq_vert0 s₁, simplex0_eq_vert0 s₂]
    by_cases h1 : (s₁.verts 0).val < (s₂.verts 0).val
    · exact (hpair _ _ h1 α).symm
    · by_cases h2 : (s₂.verts 0).val < (s₁.verts 0).val
      · exact hpair _ _ h2 α
      · have heq : s₁.verts 0 = s₂.verts 0 := Fin.ext (by omega)
        rw [heq]
  refine ⟨hconst, fun s α hne a => ?_⟩
  by_cases hnn : 0 ≤ α a
  · exact hnn
  · have ha : α a < 0 := by omega
    let b : Fin 6 := if a = 0 then 1 else 0
    have hba : b ≠ a := by
      by_cases h : a = 0
      · simp only [b, h, ↓reduceIte]; decide
      · simp only [b, h, ↓reduceIte]; exact Ne.symm h
    have hne' : c (vert0 b) α ≠ 0 := by rw [hconst (vert0 b) s α]; exact hne
    have hv := (hc.1 (vert0 b)).2.2 α hne' a ha
    obtain ⟨i, hi⟩ := hv
    exact absurd hi hba

private theorem cohom_OP5 {k : Type} [Field k] [DecidableEq k] (i : Nat) (d : Int) :
    HasCohomDim1 k (IsOP5Cocycle k d i) (IsOP5Coboundary k d i) (dimOP5 i d) := by
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hd : 0 ≤ d
    · have hdim : dimOP5 0 d = binom (d.toNat + 5) 5 := by simp [dimOP5, hd]
      rw [hdim]
      let L := comps 6 d.toNat
      have hlen : L.length = binom (d.toNat + 5) 5 := comps_length 5 d.toNat
      let expOf (j : Fin (binom (d.toNat + 5) 5)) : Exp6 :=
        fun t => ((L[j.val]'(by omega)) t : Int)
      let basis : Fin (binom (d.toNat + 5) 5) → Simplex 0 → Exp6 → k :=
        fun j _ α => if α = expOf j then 1 else 0
      refine ⟨basis, ?_, ?_, ?_⟩
      · intro j
        refine ⟨fun s => ⟨⟨[expOf j], fun α hne => ?_⟩, fun α hne => ?_, fun α hne a ha => ?_⟩,
                fun s α => ?_⟩
        · by_cases heq : α = expOf j
          · simp [heq]
          · simp only [basis, heq, ↓reduceIte] at hne; exact absurd rfl hne
        · by_cases heq : α = expOf j
          · rw [heq]
            have hmem : L[j.val]'(by omega) ∈ comps 6 d.toNat := List.getElem_mem _
            have hsum := (mem_comps_iff 6 d.toNat _).mp hmem
            rw [finNatSum6] at hsum
            simp only [expDeg, expOf]; omega
          · simp only [basis, heq, ↓reduceIte] at hne; exact absurd rfl hne
        · by_cases heq : α = expOf j
          · rw [heq] at ha; simp only [expOf] at ha; omega
          · simp only [basis, heq, ↓reduceIte] at hne; exact absurd rfl hne
        · simp only [cechDiff1, altSum, basis, sub_zero_k, sub_self]
      · intro a ha j
        have h : finSum (fun t : Fin (binom (d.toNat + 5) 5) => a t * basis t (vert0 0) (expOf j)) = 0 :=
          ha (vert0 0) (expOf j)
        have hpick : finSum (fun t : Fin (binom (d.toNat + 5) 5) => a t * basis t (vert0 0) (expOf j)) = a j := by
          rw [finSum_single j]
          · simp only [basis, ↓reduceIte, mul_one]
          · intro t hne
            have hne_exp : expOf j ≠ expOf t := by
              intro heq
              have hfun : L[j.val]'(by omega) = L[t.val]'(by omega) := by
                funext x; have hx := congrFun heq x; simp only [expOf] at hx; omega
              have hinj := comps_inj 6 d.toNat ⟨j.val, by have := j.isLt; change j.val < L.length; omega⟩ ⟨t.val, by have := t.isLt; change t.val < L.length; omega⟩ hfun
              exact hne (Fin.ext (congrArg Fin.val hinj).symm)
            simp only [basis, hne_exp, ↓reduceIte, mul_zero]
        rw [hpick] at h; exact h
      · intro c hc
        have ⟨hconst, hnn⟩ := isOP5Cocycle_zero_const c hc
        refine ⟨fun j => c (vert0 0) (expOf j), fun s α => ?_⟩
        dsimp only
        rw [hconst s (vert0 0) α]
        by_cases h0 : c (vert0 0) α = 0
        · rw [h0]
          have hsum0 : finSum (fun j => c (vert0 0) (expOf j) * basis j s α) = 0 := by
            refine (finSum_congr (fun j => ?_)).trans (finSum_zero _)
            by_cases heq : α = expOf j
            · rw [← heq, h0, zero_mul]
            · simp only [basis, heq, ↓reduceIte, mul_zero]
          rw [hsum0, sub_zero_k]
        · have hα_nn := hnn (vert0 0) α h0
          have hα_deg := (hc.1 (vert0 0)).2.1 α h0
          let f : Fin 6 → Nat := fun t => (α t).toNat
          have hf_sum : finNatSum f = d.toNat := by
            rw [finNatSum6]
            have h0' := hα_nn 0; have h1' := hα_nn 1; have h2' := hα_nn 2
            have h3' := hα_nn 3; have h4' := hα_nn 4; have h5' := hα_nn 5
            simp only [expDeg] at hα_deg
            simp only [f]; omega
          have hf_mem : f ∈ L := (mem_comps_iff 6 d.toNat f).mpr hf_sum
          obtain ⟨j₀_nat, hj₀_lt, hj₀_eq⟩ := List.getElem_of_mem hf_mem
          let j₀ : Fin (binom (d.toNat + 5) 5) := ⟨j₀_nat, by omega⟩
          have hα_eq : α = expOf j₀ := by
            funext t
            have ht := hα_nn t
            have hf_t : (L[j₀_nat]'hj₀_lt) t = (α t).toNat := congrFun hj₀_eq t
            simp only [expOf, j₀]; rw [hf_t]; omega
          have hpick : finSum (fun j => c (vert0 0) (expOf j) * basis j s α) = c (vert0 0) α := by
            rw [finSum_single j₀]
            · simp only [basis, hα_eq, ↓reduceIte, mul_one]
            · intro t hne
              have hne_exp : α ≠ expOf t := by
                rw [hα_eq]; intro heq
                have hfun : L[j₀.val]'(by omega) = L[t.val]'(by omega) := by
                  funext x; have hx := congrFun heq x; simp only [expOf] at hx; omega
                have hinj := comps_inj 6 d.toNat ⟨j₀.val, by have := j₀.isLt; change j₀.val < L.length; omega⟩ ⟨t.val, by have := t.isLt; change t.val < L.length; omega⟩ hfun
                exact hne (Fin.ext (congrArg Fin.val hinj).symm)
              simp only [basis, hne_exp, ↓reduceIte, mul_zero]
          rw [hpick, sub_self]
    · have hdim : dimOP5 0 d = 0 := by simp [dimOP5, hd]
      rw [hdim]
      refine ⟨Fin.elim0, fun j => Fin.elim0 j, fun _ _ j => Fin.elim0 j, fun c hc => ⟨Fin.elim0, fun s α => ?_⟩⟩
      simp only [finSum, sub_zero_k]
      by_cases h : c s α = 0
      · exact h
      · have hnn := (isOP5Cocycle_zero_const c hc).2 s α h
        have hdeg := (hc.1 s).2.1 α h
        have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2
        have h3 := hnn 3; have h4 := hnn 4; have h5 := hnn 5
        simp only [expDeg] at hdeg; omega
  · cases i with
    | zero => exact absurd rfl hi0
    | succ q =>
      by_cases hq4 : q < 4
      · have hdim : dimOP5 (q + 1) d = 0 := by
          simp only [dimOP5]
          have h1 : ¬ (q + 1 = 0 ∧ 0 ≤ d) := by omega
          have h2 : ¬ (q + 1 = 5 ∧ d ≤ -6) := by omega
          simp only [h1, h2, ↓reduceIte]
        rw [hdim]
        refine ⟨Fin.elim0, fun j => Fin.elim0 j, fun _ _ j => Fin.elim0 j, fun c hc => ⟨Fin.elim0, ?_⟩⟩
        have heq : (fun s α => c s α - finSum (fun j : Fin 0 => (Fin.elim0 j : k) * (Fin.elim0 j : Simplex _ → Exp6 → k) s α)) = c := by
          funext s α; simp only [finSum, sub_zero_k]
        rw [heq]
        apply isOP5Coboundary_of_neg_zero c hc
        intro s α hneg
        obtain ⟨a, ha⟩ := simplex_lt5_misses (by omega) s
        by_cases h : c s α = 0
        · exact h
        · exact absurd ((hc.1 s).2.2 α h a (hneg a)) ha
      · by_cases hq_eq : q = 4
        · subst hq_eq
          by_cases hd : d ≤ -6
          · have hdim : dimOP5 5 d = binom ((-d - 1).toNat) 5 := by simp [dimOP5, hd]
            rw [hdim]
            let m : Nat := (-d - 6).toNat
            let L := comps 6 m
            have hlen : L.length = binom ((-d - 1).toNat) 5 := by
              have h1 := comps_length 5 m
              have hm : m + 5 = (-d - 1).toNat := by simp only [m]; omega
              rw [hm] at h1; exact h1
            let expOf (j : Fin (binom ((-d - 1).toNat) 5)) : Exp6 :=
              fun t => -1 - ((L[j.val]'(by omega)) t : Int)
            let basis : Fin (binom ((-d - 1).toNat) 5) → Simplex 5 → Exp6 → k :=
              fun j _ α => if α = expOf j then 1 else 0
            refine ⟨basis, ?_, ?_, ?_⟩
            · intro j
              refine ⟨fun s => ⟨⟨[expOf j], fun α hne => ?_⟩, fun α hne => ?_, fun α _ a _ => ?_⟩,
                      fun s => False.elim (simplex_ge_six_empty (q := 6) (by omega) s)⟩
              · by_cases heq : α = expOf j
                · simp [heq]
                · simp only [basis, heq, ↓reduceIte] at hne; exact absurd rfl hne
              · by_cases heq : α = expOf j
                · rw [heq]
                  let f := L[j.val]'(by rw [hlen]; exact j.isLt)
                  have hmem : f ∈ comps 6 m := List.getElem_mem _
                  have hsum := (mem_comps_iff 6 m f).mp hmem
                  rw [finNatSum6] at hsum
                  change (-1 - (f 0 : Int)) + (-1 - (f 1 : Int)) + (-1 - (f 2 : Int)) +
                         (-1 - (f 3 : Int)) + (-1 - (f 4 : Int)) + (-1 - (f 5 : Int)) = d
                  simp only [m] at hsum; omega
                · simp only [basis, heq, ↓reduceIte] at hne; exact absurd rfl hne
              · rw [simplex5_eq_sTop s]; exact ⟨a, rfl⟩
            · intro a ha j
              have h : finSum (fun t : Fin (binom ((-d - 1).toNat) 5) => a t * basis t sTop (expOf j)) = 0 :=
                isOP5Coboundary_sTop_neg_zero _ ha (expOf j) (fun t => by simp only [expOf]; omega)
              have hpick : finSum (fun t : Fin (binom ((-d - 1).toNat) 5) => a t * basis t sTop (expOf j)) = a j := by
                rw [finSum_single j]
                · simp only [basis, ↓reduceIte, mul_one]
                · intro t hne
                  have hne_exp : expOf j ≠ expOf t := by
                    intro heq
                    have hfun : L[j.val]'(by omega) = L[t.val]'(by omega) := by
                      funext x; have hx := congrFun heq x; simp only [expOf] at hx; omega
                    have hinj := comps_inj 6 m ⟨j.val, by have := j.isLt; change j.val < L.length; omega⟩ ⟨t.val, by have := t.isLt; change t.val < L.length; omega⟩ hfun
                    exact hne (Fin.ext (congrArg Fin.val hinj).symm)
                  simp only [basis, hne_exp, ↓reduceIte, mul_zero]
              rw [hpick] at h; exact h
            · intro c hc
              let a : Fin (binom ((-d - 1).toNat) 5) → k := fun j => c sTop (expOf j)
              refine ⟨a, ?_⟩
              have hbasis_op : ∀ (s : Simplex 5) (j : Fin (binom ((-d - 1).toNat) 5)), IsOP5 k d s (basis j s) := by
                intro s j
                refine ⟨⟨[expOf j], fun α hne => ?_⟩, fun α hne => ?_, fun α _ t _ => by rw [simplex5_eq_sTop s]; exact ⟨t, rfl⟩⟩
                · by_cases heq : α = expOf j
                  · simp [heq]
                  · simp only [basis, heq, ↓reduceIte] at hne; exact absurd rfl hne
                · by_cases heq : α = expOf j
                  · rw [heq]
                    let f := L[j.val]'(by rw [hlen]; exact j.isLt)
                    have hmem : f ∈ comps 6 m := List.getElem_mem _
                    have hsum := (mem_comps_iff 6 m f).mp hmem
                    rw [finNatSum6] at hsum
                    change (-1 - (f 0 : Int)) + (-1 - (f 1 : Int)) + (-1 - (f 2 : Int)) +
                           (-1 - (f 3 : Int)) + (-1 - (f 4 : Int)) + (-1 - (f 5 : Int)) = d
                    simp only [m] at hsum; omega
                  · simp only [basis, heq, ↓reduceIte] at hne; exact absurd rfl hne
              have hdiff_coc : IsOP5Cocycle k d 5 (fun s α => c s α - finSum (fun j => a j * basis j s α)) :=
                ⟨fun s => isOP5_sub (hc.1 s) (isOP5_linComb a (fun j => hbasis_op s j)),
                 fun s => False.elim (simplex_ge_six_empty (q := 6) (by omega) s)⟩
              apply isOP5Coboundary_of_neg_zero _ hdiff_coc
              intro s α hneg
              rw [simplex5_eq_sTop s]
              by_cases h0 : c sTop α = 0
              · rw [h0]
                have hsum0 : finSum (fun j => a j * basis j sTop α) = 0 := by
                  refine (finSum_congr (fun j => ?_)).trans (finSum_zero _)
                  by_cases heq : α = expOf j
                  · simp only [a]; rw [← heq, h0, zero_mul]
                  · simp only [basis, heq, ↓reduceIte, mul_zero]
                rw [hsum0, sub_zero_k]
              · have hα_deg := (hc.1 sTop).2.1 α h0
                let f : Fin 6 → Nat := fun t => (-α t - 1).toNat
                have hf_sum : finNatSum f = m := by
                  rw [finNatSum6]
                  have h0' := hneg 0; have h1' := hneg 1; have h2' := hneg 2
                  have h3' := hneg 3; have h4' := hneg 4; have h5' := hneg 5
                  simp only [expDeg] at hα_deg
                  simp only [f, m]; omega
                have hf_mem : f ∈ L := (mem_comps_iff 6 m f).mpr hf_sum
                obtain ⟨j₀_nat, hj₀_lt, hj₀_eq⟩ := List.getElem_of_mem hf_mem
                let j₀ : Fin (binom ((-d - 1).toNat) 5) := ⟨j₀_nat, by omega⟩
                have hα_eq : α = expOf j₀ := by
                  funext t
                  have ht := hneg t
                  have hf_t : (L[j₀_nat]'hj₀_lt) t = (-α t - 1).toNat := congrFun hj₀_eq t
                  simp only [expOf, j₀]; rw [hf_t]; omega
                have hpick : finSum (fun j => a j * basis j sTop α) = c sTop α := by
                  rw [finSum_single j₀]
                  · simp only [a]; simp only [basis, hα_eq, ↓reduceIte, mul_one]
                  · intro t hne
                    have hne_exp : α ≠ expOf t := by
                      rw [hα_eq]; intro heq
                      have hfun : L[j₀.val]'(by omega) = L[t.val]'(by omega) := by
                        funext x; have hx := congrFun heq x; simp only [expOf] at hx; omega
                      have hinj := comps_inj 6 m ⟨j₀.val, by have := j₀.isLt; change j₀.val < L.length; omega⟩ ⟨t.val, by have := t.isLt; change t.val < L.length; omega⟩ hfun
                      exact hne (Fin.ext (congrArg Fin.val hinj).symm)
                    simp only [basis, hne_exp, ↓reduceIte, mul_zero]
                rw [hpick, sub_self]
          · have hdim : dimOP5 5 d = 0 := by simp [dimOP5, hd]
            rw [hdim]
            refine ⟨Fin.elim0, fun j => Fin.elim0 j, fun _ _ j => Fin.elim0 j, fun c hc => ⟨Fin.elim0, ?_⟩⟩
            have heq : (fun s α => c s α - finSum (fun j : Fin 0 => (Fin.elim0 j : k) * (Fin.elim0 j : Simplex _ → Exp6 → k) s α)) = c := by
              funext s α; simp only [finSum, sub_zero_k]
            rw [heq]
            apply isOP5Coboundary_of_neg_zero c hc
            intro s α hneg
            by_cases h : c s α = 0
            · exact h
            · have hdeg := (hc.1 s).2.1 α h
              have h0 := hneg 0; have h1 := hneg 1; have h2 := hneg 2
              have h3 := hneg 3; have h4 := hneg 4; have h5 := hneg 5
              simp only [expDeg] at hdeg; omega
        · have hdim : dimOP5 (q + 1) d = 0 := by
            simp only [dimOP5]
            have h1 : ¬ (q + 1 = 0 ∧ 0 ≤ d) := by omega
            have h2 : ¬ (q + 1 = 5 ∧ d ≤ -6) := by omega
            simp only [h1, h2, ↓reduceIte]
          rw [hdim]
          refine ⟨Fin.elim0, fun j => Fin.elim0 j, fun _ _ j => Fin.elim0 j, fun c _ => ⟨Fin.elim0, ?_⟩⟩
          refine ⟨fun _ => fun _ => 0, fun s => isOP5_zero d s, fun s => False.elim (simplex_ge_six_empty (q := q + 1) (by omega) s)⟩

/-! ## Section 4: Čech Cohomology `H^i(G(2,4)_k, 𝒪_G(d))` -/

private def listMax0 : List Exp6 → Int
  | [] => 0
  | α :: rest => if α 0 ≤ listMax0 rest then listMax0 rest else α 0

private lemma listMax0_ge : ∀ (L : List Exp6) (α : Exp6), α ∈ L → α 0 ≤ listMax0 L
  | [], _, h => absurd h (List.not_mem_nil)
  | β :: rest, α, h => by
    simp only [listMax0]
    rcases List.mem_cons.mp h with rfl | hmem
    · by_cases hle : α 0 ≤ listMax0 rest
      · rw [if_pos hle]; exact hle
      · rw [if_neg hle]; exact Int.le_refl _
    · have ih := listMax0_ge rest α hmem
      by_cases hle : β 0 ≤ listMax0 rest
      · simp only [hle, ↓reduceIte]; exact ih
      · simp only [hle, ↓reduceIte]; omega

private lemma mulQ_inj {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    {h : Exp6 → k} (hh : IsOP5 k d s h) (hmul : ∀ α : Exp6, mulQ h α = 0) :
    ∀ α : Exp6, h α = 0 := by
  obtain ⟨L, hL⟩ := hh.1
  let M : Int := listMax0 L
  have hbound : ∀ α : Exp6, M < α 0 → h α = 0 := by
    intro α hgt
    by_cases h0 : h α = 0
    · exact h0
    · have hle := listMax0_ge L α (hL α h0)
      omega
  have hind : ∀ (N : Nat) (α : Exp6), M + 1 - α 0 ≤ (N : Int) → h α = 0 := by
    intro N
    induction N with
    | zero =>
      intro α hle
      exact hbound α (by omega)
    | succ N ih =>
      intro α hle
      let β : Exp6 := fun t => α t + (if t = 0 then 1 else 0) + (if t = 5 then 1 else 0)
      have h05 : expShift 0 5 β = α := by
        funext t
        simp only [expShift, β]
        omega
      have h14_0 : (expShift 1 4 β) 0 = α 0 + 1 := by
        simp only [expShift, β]
        have h01 : (0 : Fin 6) ≠ 1 := by decide
        have h04 : (0 : Fin 6) ≠ 4 := by decide
        have h05' : (0 : Fin 6) ≠ 5 := by decide
        simp only [h01, h04, h05', ↓reduceIte]; omega
      have h23_0 : (expShift 2 3 β) 0 = α 0 + 1 := by
        simp only [expShift, β]
        have h02 : (0 : Fin 6) ≠ 2 := by decide
        have h03 : (0 : Fin 6) ≠ 3 := by decide
        have h05' : (0 : Fin 6) ≠ 5 := by decide
        simp only [h02, h03, h05', ↓reduceIte]; omega
      have hz14 : h (expShift 1 4 β) = 0 := ih _ (by rw [h14_0]; omega)
      have hz23 : h (expShift 2 3 β) = 0 := ih _ (by rw [h23_0]; omega)
      have hq := hmul β
      simp only [mulQ, h05, hz14, hz23, sub_zero_k, add_zero] at hq
      exact hq
  intro α
  exact hind (M + 1 - α 0).toNat α (by omega)

private lemma mulQ_inj_eq {k : Type} [Field k] {d : Int} {q : Nat} {s : Simplex q}
    {h₁ h₂ : Exp6 → k} (hh₁ : IsOP5 k d s h₁) (hh₂ : IsOP5 k d s h₂)
    (heq : ∀ α : Exp6, mulQ h₁ α = mulQ h₂ α) : ∀ α : Exp6, h₁ α = h₂ α := by
  have h0 : ∀ α : Exp6, h₁ α - h₂ α = 0 :=
    mulQ_inj (isOP5_sub hh₁ hh₂) (fun α => by
      simp only [mulQ_sub, heq α, sub_self])
  intro α
  calc h₁ α = (h₁ α - h₂ α) + h₂ α := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    _ = 0 + h₂ α := by rw [h0 α]
    _ = h₂ α := zero_add _

private lemma cechDiff1_mulQ {k : Type} [Field k] {q : Nat} (c : Simplex q → Exp6 → k)
    (s : Simplex (q + 1)) (α : Exp6) :
    cechDiff1 (fun t β => mulQ (c t) β) s α = mulQ (cechDiff1 c s) α := by
  simp only [cechDiff1, mulQ, altSum_eq_finSum_signPow]
  rw [← finSum_sub, ← finSum_add]
  refine finSum_congr (fun j => ?_)
  rw [mul_add, mul_sub]

private lemma isOP5_of_face_verts {k : Type} [Field k] {d : Int} {q₁ q₂ : Nat}
    {s₁ : Simplex q₁} {s₂ : Simplex q₂} {f : Exp6 → k}
    (hf : IsOP5 k d s₁ f) (hsub : ∀ a : Fin 6, s₁.hasVert a → s₂.hasVert a) :
    IsOP5 k d s₂ f :=
  ⟨hf.1, hf.2.1, fun α hne a ha => hsub a (hf.2.2 α hne a ha)⟩

private lemma mulQ_surj_neg_basis {k : Type} [Field k] (N : Nat) :
    ∀ (d : Int) (α : Exp6),
      expDeg α = d → (∀ a : Fin 6, α a < 0) →
      (-α 1 - 1).toNat + (-α 2 - 1).toNat ≤ N →
      ∃ h : Exp6 → k, IsOP5 k (d - 2) sTop h ∧
        ∀ β : Exp6, (∀ a : Fin 6, β a < 0) → mulQ h β = if β = α then 1 else 0 := by
  induction N with
  | zero =>
    intro d α hdeg hneg hN
    have h1 : α 1 = -1 := by have := hneg 1; omega
    have h2 : α 2 = -1 := by have := hneg 2; omega
    let γ : Exp6 := expShift 0 5 α
    let h : Exp6 → k := fun β => if β = γ then 1 else 0
    refine ⟨h, ⟨⟨[γ], fun β hne => by
      by_cases heq : β = γ
      · simp [heq]
      · simp only [h, heq, ↓reduceIte] at hne; exact absurd rfl hne⟩,
      fun β hne => by
        by_cases heq : β = γ
        · rw [heq]; simp only [expDeg, γ, expShift, Fin.reduceEq, ↓reduceIte] at hdeg ⊢; omega
        · simp only [h, heq, ↓reduceIte] at hne; exact absurd rfl hne,
      fun _ _ a _ => ⟨a, rfl⟩⟩, fun β hβneg => ?_⟩
    have hne14 : expShift 1 4 β ≠ γ := by
      intro heq
      have c1 := congrFun heq 1
      simp only [expShift, γ, Fin.reduceEq, ↓reduceIte] at c1
      have := hβneg 1; omega
    have hne23 : expShift 2 3 β ≠ γ := by
      intro heq
      have c2 := congrFun heq 2
      simp only [expShift, γ, Fin.reduceEq, ↓reduceIte] at c2
      have := hβneg 2; omega
    have hiff : expShift 0 5 β = γ ↔ β = α := by
      constructor
      · intro heq; funext t
        have ht := congrFun heq t
        simp only [expShift, γ] at ht; omega
      · intro heq; rw [heq]
    dsimp only [mulQ, h]
    rw [if_neg hne14, if_neg hne23, sub_zero_k, add_zero]
    by_cases hβα : β = α
    · rw [if_pos hβα, if_pos (hiff.mpr hβα)]
    · rw [if_neg hβα, if_neg (fun heq => hβα (hiff.mp heq))]
  | succ N ih =>
    intro d α hdeg hneg hN
    let γ : Exp6 := expShift 0 5 α
    let h₀ : Exp6 → k := fun β => if β = γ then 1 else 0
    have hh₀ : IsOP5 k (d - 2) sTop h₀ :=
      ⟨⟨[γ], fun β hne => by
        by_cases heq : β = γ
        · simp [heq]
        · simp only [h₀, heq, ↓reduceIte] at hne; exact absurd rfl hne⟩,
       fun β hne => by
         by_cases heq : β = γ
         · rw [heq]; simp only [expDeg, γ, expShift, Fin.reduceEq, ↓reduceIte] at hdeg ⊢; omega
         · simp only [h₀, heq, ↓reduceIte] at hne; exact absurd rfl hne,
       fun _ _ a _ => ⟨a, rfl⟩⟩
    let β₁ : Exp6 := fun t => γ t + (if t = 1 then 1 else 0) + (if t = 4 then 1 else 0)
    let β₂ : Exp6 := fun t => γ t + (if t = 2 then 1 else 0) + (if t = 3 then 1 else 0)
    have h1 : ∃ h₁ : Exp6 → k, IsOP5 k (d - 2) sTop h₁ ∧
        ∀ β : Exp6, (∀ a : Fin 6, β a < 0) → mulQ h₁ β = if expShift 1 4 β = γ then 1 else 0 := by
      by_cases hneg1 : ∀ a : Fin 6, β₁ a < 0
      · have hdeg1 : expDeg β₁ = d := by simp only [expDeg, β₁, γ, expShift, Fin.reduceEq, ↓reduceIte] at hdeg ⊢; omega
        have hN1 : (-β₁ 1 - 1).toNat + (-β₁ 2 - 1).toNat ≤ N := by
          have ha1 := hneg 1; have ha2 := hneg 2
          have hb1 : β₁ 1 = α 1 + 1 := by simp only [β₁, γ, expShift, Fin.reduceEq, ↓reduceIte]; omega
          have hb2 : β₁ 2 = α 2 := by simp only [β₁, γ, expShift, Fin.reduceEq, ↓reduceIte]; omega
          have hb1_lt := hneg1 1
          omega
        obtain ⟨h₁, hh₁, hmul1⟩ := ih d β₁ hdeg1 hneg1 hN1
        refine ⟨h₁, hh₁, fun β hβneg => ?_⟩
        rw [hmul1 β hβneg]
        have hiff : expShift 1 4 β = γ ↔ β = β₁ := by
          constructor
          · intro heq; funext t; have ht := congrFun heq t; simp only [expShift, β₁] at ht ⊢; omega
          · intro heq; rw [heq]; funext t; simp only [expShift, β₁]; omega
        by_cases h : β = β₁
        · rw [if_pos h, if_pos (hiff.mpr h)]
        · rw [if_neg h, if_neg (fun heq => h (hiff.mp heq))]
      · refine ⟨fun _ => 0, isOP5_zero (d - 2) sTop, fun β hβneg => ?_⟩
        have hne : expShift 1 4 β ≠ γ := by
          intro heq
          have hβeq : β = β₁ := by
            funext t; have ht := congrFun heq t; simp only [expShift, β₁] at ht ⊢; omega
          rw [hβeq] at hβneg
          exact hneg1 hβneg
        rw [if_neg hne]
        simp only [mulQ, sub_zero_k, add_zero]
    have h2 : ∃ h₂ : Exp6 → k, IsOP5 k (d - 2) sTop h₂ ∧
        ∀ β : Exp6, (∀ a : Fin 6, β a < 0) → mulQ h₂ β = if expShift 2 3 β = γ then 1 else 0 := by
      by_cases hneg2 : ∀ a : Fin 6, β₂ a < 0
      · have hdeg2 : expDeg β₂ = d := by simp only [expDeg, β₂, γ, expShift, Fin.reduceEq, ↓reduceIte] at hdeg ⊢; omega
        have hN2 : (-β₂ 1 - 1).toNat + (-β₂ 2 - 1).toNat ≤ N := by
          have ha1 := hneg 1; have ha2 := hneg 2
          have hb1 : β₂ 1 = α 1 := by simp only [β₂, γ, expShift, Fin.reduceEq, ↓reduceIte]; omega
          have hb2 : β₂ 2 = α 2 + 1 := by simp only [β₂, γ, expShift, Fin.reduceEq, ↓reduceIte]; omega
          have hb2_lt := hneg2 2
          omega
        obtain ⟨h₂, hh₂, hmul2⟩ := ih d β₂ hdeg2 hneg2 hN2
        refine ⟨h₂, hh₂, fun β hβneg => ?_⟩
        rw [hmul2 β hβneg]
        have hiff : expShift 2 3 β = γ ↔ β = β₂ := by
          constructor
          · intro heq; funext t; have ht := congrFun heq t; simp only [expShift, β₂] at ht ⊢; omega
          · intro heq; rw [heq]; funext t; simp only [expShift, β₂]; omega
        by_cases h : β = β₂
        · rw [if_pos h, if_pos (hiff.mpr h)]
        · rw [if_neg h, if_neg (fun heq => h (hiff.mp heq))]
      · refine ⟨fun _ => 0, isOP5_zero (d - 2) sTop, fun β hβneg => ?_⟩
        have hne : expShift 2 3 β ≠ γ := by
          intro heq
          have hβeq : β = β₂ := by
            funext t; have ht := congrFun heq t; simp only [expShift, β₂] at ht ⊢; omega
          rw [hβeq] at hβneg
          exact hneg2 hβneg
        rw [if_neg hne]
        simp only [mulQ, sub_zero_k, add_zero]
    obtain ⟨h₁, hh₁, hmul1⟩ := h1
    obtain ⟨h₂, hh₂, hmul2⟩ := h2
    refine ⟨fun β => h₀ β + h₁ β - h₂ β, isOP5_sub (isOP5_add hh₀ hh₁) hh₂, fun β hβneg => ?_⟩
    rw [mulQ_sub, mulQ_add, hmul1 β hβneg, hmul2 β hβneg]
    have hiff05 : expShift 0 5 β = γ ↔ β = α := by
      constructor
      · intro heq; funext t; have ht := congrFun heq t; simp only [expShift, γ] at ht; omega
      · intro heq; rw [heq]
    have h05 : h₀ (expShift 0 5 β) = if β = α then 1 else 0 := by
      simp only [h₀]
      by_cases h : β = α
      · rw [if_pos h, if_pos (hiff05.mpr h)]
      · rw [if_neg h, if_neg (fun heq => h (hiff05.mp heq))]
    have hm0 : mulQ h₀ β = (if β = α then (1 : k) else 0) -
        (if expShift 1 4 β = γ then (1 : k) else 0) + (if expShift 2 3 β = γ then (1 : k) else 0) := by
      simp only [mulQ]; rw [h05]
    rw [hm0]
    let A : k := if β = α then 1 else 0
    let B : k := if expShift 1 4 β = γ then 1 else 0
    let C : k := if expShift 2 3 β = γ then 1 else 0
    change (A - B + C) + B - C = A
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc A (-B) C, add_assoc A (-B + C) B,
        add_comm (-B + C) B, ← add_assoc B (-B) C, add_neg_cancel, zero_add,
        add_assoc A C (-C), add_neg_cancel, add_zero]

private lemma mulQ_surj_neg {k : Type} [Field k] {d : Int} {f : Exp6 → k}
    (hf : IsOP5 k d sTop f) :
    ∃ h : Exp6 → k, IsOP5 k (d - 2) sTop h ∧
      ∀ α : Exp6, (∀ a : Fin 6, α a < 0) → f α - mulQ h α = 0 := by
  obtain ⟨L, hL⟩ := hf.1
  suffices hlist : ∀ (M : List Exp6),
      (∀ α ∈ M, f α ≠ 0 → expDeg α = d) →
      ∃ h : Exp6 → k, IsOP5 k (d - 2) sTop h ∧
        ∀ α : Exp6, (∀ a : Fin 6, α a < 0) →
          mulQ h α = if α ∈ M then f α else 0 by
    obtain ⟨h, hh, hmul⟩ := hlist L (fun α _ hne => hf.2.1 α hne)
    refine ⟨h, hh, fun α hneg => ?_⟩
    rw [hmul α hneg]
    by_cases hmem : α ∈ L
    · rw [if_pos hmem, sub_self]
    · rw [if_neg hmem]
      by_cases h0 : f α = 0
      · rw [h0, sub_zero_k]
      · exact absurd (hL α h0) hmem
  intro M
  induction M with
  | nil =>
    intro _
    refine ⟨fun _ => 0, isOP5_zero (d - 2) sTop, fun α _ => ?_⟩
    simp only [List.not_mem_nil, ↓reduceIte, mulQ, sub_zero_k, add_zero]
  | cons α rest ih =>
    intro hdegM
    obtain ⟨hr, hhr, hmulr⟩ := ih (fun β hmem => hdegM β (List.mem_cons_of_mem α hmem))
    by_cases hmem : α ∈ rest
    · refine ⟨hr, hhr, fun β hneg => ?_⟩
      rw [hmulr β hneg]
      have hiff : β ∈ α :: rest ↔ β ∈ rest := by
        simp only [List.mem_cons]
        exact ⟨fun h => h.elim (fun heq => heq ▸ hmem) id, Or.inr⟩
      by_cases hb : β ∈ rest
      · rw [if_pos hb, if_pos (hiff.mpr hb)]
      · rw [if_neg hb, if_neg (fun h => hb (hiff.mp h))]
    · by_cases hzero : f α = 0
      · refine ⟨hr, hhr, fun β hneg => ?_⟩
        rw [hmulr β hneg]
        by_cases hβα : β = α
        · rw [hβα, if_neg hmem, if_pos (List.mem_cons_self), hzero]
        · have hiff : β ∈ α :: rest ↔ β ∈ rest := by
            simp only [List.mem_cons, hβα, false_or]
          by_cases hb : β ∈ rest
          · rw [if_pos hb, if_pos (hiff.mpr hb)]
          · rw [if_neg hb, if_neg (fun h => hb (hiff.mp h))]
      · cases hfn : firstNonNeg α with
        | some a₀ =>
          have ha₀ := firstNonNeg_some hfn
          refine ⟨hr, hhr, fun β hneg => ?_⟩
          rw [hmulr β hneg]
          have hne : β ≠ α := fun heq => by have := hneg a₀; rw [heq] at this; omega
          have hiff : β ∈ α :: rest ↔ β ∈ rest := by
            simp only [List.mem_cons, hne, false_or]
          by_cases hb : β ∈ rest
          · rw [if_pos hb, if_pos (hiff.mpr hb)]
          · rw [if_neg hb, if_neg (fun h => hb (hiff.mp h))]
        | none =>
          have hαneg := firstNonNeg_none hfn
          have hαdeg := hdegM α (List.mem_cons_self) hzero
          obtain ⟨hα, hhα, hmulα⟩ := mulQ_surj_neg_basis (k := k)
            ((-α 1 - 1).toNat + (-α 2 - 1).toNat) d α hαdeg hαneg (Nat.le_refl _)
          refine ⟨fun β => f α * hα β + hr β, isOP5_add (isOP5_smul (f α) hhα) hhr, fun β hneg => ?_⟩
          rw [mulQ_add, mulQ_smul, hmulα β hneg, hmulr β hneg]
          by_cases hβα : β = α
          · rw [hβα, if_pos rfl, if_neg hmem, if_pos (List.mem_cons_self), mul_one, add_zero]
          · rw [if_neg hβα, mul_zero, zero_add]
            have hiff : β ∈ α :: rest ↔ β ∈ rest := by
              simp only [List.mem_cons, hβα, false_or]
            by_cases hb : β ∈ rest
            · rw [if_pos hb, if_pos (hiff.mpr hb)]
            · rw [if_neg hb, if_neg (fun h => hb (hiff.mp h))]

private lemma isSubspace_IsOP5Cocycle {k : Type} [Field k] (d : Int) (q : Nat) :
    IsSubspace k (fun f : Simplex q × Exp6 → k => IsOP5Cocycle k d q (fun s α => f (s, α))) :=
  ⟨⟨fun s => isOP5_zero d s, fun s α => by
      simp only [cechDiff1, altSum_eq_finSum_signPow]
      exact (finSum_congr (fun _ => mul_zero _)).trans (finSum_zero _)⟩,
   fun f g hf hg => ⟨fun s => isOP5_add (hf.1 s) (hg.1 s), fun s α => by
      simp only [cechDiff1, altSum_eq_finSum_signPow]
      have hadd : finSum (fun j => signPow j.val * (f (s.face j, α) + g (s.face j, α))) =
          finSum (fun j => signPow j.val * f (s.face j, α)) +
          finSum (fun j => signPow j.val * g (s.face j, α)) := by
        rw [← finSum_add]; exact finSum_congr (fun j => mul_add _ _ _)
      rw [hadd]
      have h1 := hf.2 s α; have h2 := hg.2 s α
      simp only [cechDiff1, altSum_eq_finSum_signPow] at h1 h2
      rw [h1, h2, add_zero]⟩,
   fun a f hf => ⟨fun s => isOP5_smul a (hf.1 s), fun s α => by
      simp only [cechDiff1, altSum_eq_finSum_signPow]
      have hsm : finSum (fun j => signPow j.val * (a * f (s.face j, α))) =
          a * finSum (fun j => signPow j.val * f (s.face j, α)) := by
        rw [← finSum_mul_left]; exact finSum_congr (fun j => (mul_left_comm_k _ _ _))
      rw [hsm]
      have h1 := hf.2 s α; simp only [cechDiff1, altSum_eq_finSum_signPow] at h1
      rw [h1, mul_zero]⟩⟩

private lemma isSubspace_IsOP5Coboundary {k : Type} [Field k] (d : Int) :
    ∀ (q : Nat), IsSubspace k (fun f : Simplex q × Exp6 → k => IsOP5Coboundary k d q (fun s α => f (s, α)))
  | 0 => ⟨fun _ _ => rfl,
          fun f g hf hg s α => by
            have h1 : f (s, α) = 0 := hf s α
            have h2 : g (s, α) = 0 := hg s α
            change f (s, α) + g (s, α) = 0; rw [h1, h2, add_zero],
          fun a f hf s α => by
            have h1 : f (s, α) = 0 := hf s α
            change a * f (s, α) = 0; rw [h1, mul_zero]⟩
  | q + 1 =>
    ⟨⟨fun _ _ => 0, fun s => isOP5_zero d s, fun s α => by
        simp only [cechDiff1, altSum_eq_finSum_signPow]
        exact ((finSum_congr (fun _ => mul_zero _)).trans (finSum_zero _)).symm⟩,
     fun f g ⟨b₁, hb₁, hcb₁⟩ ⟨b₂, hb₂, hcb₂⟩ =>
       ⟨fun s α => b₁ s α + b₂ s α, fun s => isOP5_add (hb₁ s) (hb₂ s), fun s α => by
          have h1 : f (s, α) = cechDiff1 b₁ s α := hcb₁ s α
          have h2 : g (s, α) = cechDiff1 b₂ s α := hcb₂ s α
          change f (s, α) + g (s, α) = _
          rw [h1, h2]
          simp only [cechDiff1, altSum_eq_finSum_signPow, ← finSum_add]
          exact finSum_congr (fun j => (mul_add _ _ _).symm)⟩,
     fun a f ⟨b, hb, hcb⟩ =>
       ⟨fun s α => a * b s α, fun s => isOP5_smul a (hb s), fun s α => by
          have h1 : f (s, α) = cechDiff1 b s α := hcb s α
          change a * f (s, α) = _
          rw [h1]
          simp only [cechDiff1, altSum_eq_finSum_signPow, ← finSum_mul_left]
          exact finSum_congr (fun j => mul_left_comm_k _ _ _)⟩⟩

private lemma isSubspace_IsOGCoboundary {k : Type} [Field k] (d : Int) :
    ∀ (q : Nat), IsSubspace k (fun f : Simplex q × Exp6 → k => IsOGCoboundary k d q (fun s α => f (s, α)))
  | 0 => ⟨fun s => isOGRel_refl d s _,
          fun _ _ hf hg s => by simpa only [add_zero] using isOGRel_add (hf s) (hg s),
          fun a _ hf s => by simpa only [mul_zero] using isOGRel_smul a (hf s)⟩
  | q + 1 =>
    ⟨⟨fun _ _ => 0, fun s => isOP5_zero d s, fun s => by
        have h0 : cechDiff1 (fun (_ : Simplex q) (_ : Exp6) => (0 : k)) s = fun _ => 0 := by
          funext α; simp only [cechDiff1, altSum_eq_finSum_signPow]
          exact (finSum_congr (fun _ => mul_zero _)).trans (finSum_zero _)
        rw [h0]; exact isOGRel_refl d s _⟩,
     fun _ _ ⟨b₁, hb₁, hcb₁⟩ ⟨b₂, hb₂, hcb₂⟩ =>
       ⟨fun s α => b₁ s α + b₂ s α, fun s => isOP5_add (hb₁ s) (hb₂ s), fun s => by
          have hadd : cechDiff1 (fun t α => b₁ t α + b₂ t α) s =
              fun α => cechDiff1 b₁ s α + cechDiff1 b₂ s α := by
            funext α; simp only [cechDiff1, altSum_eq_finSum_signPow, ← finSum_add]
            exact finSum_congr (fun j => mul_add _ _ _)
          rw [hadd]; exact isOGRel_add (hcb₁ s) (hcb₂ s)⟩,
     fun a _ ⟨b, hb, hcb⟩ =>
       ⟨fun s α => a * b s α, fun s => isOP5_smul a (hb s), fun s => by
          have hsm : cechDiff1 (fun t α => a * b t α) s = fun α => a * cechDiff1 b s α := by
            funext α; simp only [cechDiff1, altSum_eq_finSum_signPow, ← finSum_mul_left]
            exact finSum_congr (fun j => mul_left_comm_k _ _ _)
          rw [hsm]; exact isOGRel_smul a (hcb s)⟩⟩

private def encodeSimplex : ∀ {m : Nat}, (Fin m → Fin 6) → Nat
  | 0, _ => 0
  | _ + 1, f => (f 0).val + 6 * encodeSimplex (fun i => f i.succ)

private def decodeSimplex : ∀ (m : Nat), Nat → Fin m → Fin 6
  | 0, _, i => Fin.elim0 i
  | m + 1, n, i =>
    if h : i.val = 0 then ⟨n % 6, Nat.mod_lt _ (by omega)⟩
    else decodeSimplex m (n / 6) ⟨i.val - 1, by omega⟩

private theorem cohom_OG {k : Type} [Field k] [DecidableEq k] (i : Nat) (d : Int) :
    HasCohomDim1 k (IsOGCocycle k d i) (IsOGCoboundary k d i) (dimO i d) := by
  by_cases hi0 : i = 0
  · subst hi0
    have hdim_eq : dimO 0 d = dimOP5 0 d - dimOP5 0 (d - 2) := by
      simp only [dimO, dimOP5]
      by_cases hd0 : 0 ≤ d
      · simp only [hd0, and_self, ↓reduceIte]
        by_cases hd2 : 0 ≤ d - 2
        · simp only [hd2, and_self, ↓reduceIte]
          have h1 : (d - 2).toNat + 5 = d.toNat + 3 := by omega
          rw [h1]
        · have h05 : ¬ (0 = 5 ∧ d - 2 ≤ -6) := by omega
          simp only [hd2, h05, and_false, ↓reduceIte]
          have hlt : d.toNat + 3 < 5 := by omega
          rw [binom_lt (d.toNat + 3) 5 hlt]
      · have hd2 : ¬ (0 ≤ d - 2) := by omega
        simp only [hd0, hd2, and_false, ↓reduceIte]; rfl
    rw [hdim_eq, hasCohomDim1_iff_hasDim]
    let Z1 : (Simplex 0 × Exp6 → k) → Prop := fun f => IsOP5Cocycle k (d - 2) 0 (fun s α => f (s, α))
    let B1 : (Simplex 0 × Exp6 → k) → Prop := fun f => IsOP5Coboundary k (d - 2) 0 (fun s α => f (s, α))
    let Z2 : (Simplex 0 × Exp6 → k) → Prop := fun f => IsOP5Cocycle k d 0 (fun s α => f (s, α))
    let B2 : (Simplex 0 × Exp6 → k) → Prop := fun f => IsOP5Coboundary k d 0 (fun s α => f (s, α))
    let Z3 : (Simplex 0 × Exp6 → k) → Prop := fun f => IsOGCocycle k d 0 (fun s α => f (s, α))
    let B3 : (Simplex 0 × Exp6 → k) → Prop := fun f => IsOGCoboundary k d 0 (fun s α => f (s, α))
    let fMap : LinMap k Z1 B1 Z2 B2 :=
      { fn := fun u p => mulQ (fun α => u (p.1, α)) p.2
        map_add := fun u v ⟨s, α⟩ => mulQ_add (fun β => u (s, β)) (fun β => v (s, β)) α
        map_smul := fun a u ⟨s, α⟩ => mulQ_smul a (fun β => u (s, β)) α
        map_Z := fun u hu => ⟨fun s => isOP5_mulQ (hu.1 s), fun s α => by
          rw [cechDiff1_mulQ (fun t β => u (t, β)) s α]
          have h0 : cechDiff1 (fun t β => u (t, β)) s = fun _ => 0 := funext (hu.2 s)
          rw [h0]; simp only [mulQ, sub_zero_k, add_zero]⟩
        map_B := fun u hu s α => by
          change mulQ (fun β => u (s, β)) α = 0
          have h0 : (fun β => u (s, β)) = fun _ => 0 := funext (hu s)
          rw [h0]; simp only [mulQ, sub_zero_k, add_zero] }
    let gMap : LinMap k Z2 B2 Z3 B3 :=
      { fn := fun v => v
        map_add := fun _ _ _ => rfl
        map_smul := fun _ _ _ => rfl
        map_Z := fun v hv => ⟨hv.1, fun s => by
          have h0 : cechDiff1 (fun t α => v (t, α)) s = fun _ => 0 := funext (hv.2 s)
          rw [h0]; exact isOGRel_refl d s _⟩
        map_B := fun v hv s => by
          change IsOGRel k d s (fun α => v (s, α)) (fun _ => 0)
          have h0 : (fun α => v (s, α)) = fun _ => 0 := funext (hv s)
          rw [h0]; exact isOGRel_refl d s _ }
    refine (hasDim_ses_right (isSubspace_IsOP5Cocycle (d - 2) 0) (isSubspace_IsOP5Cocycle d 0)
      (isSubspace_IsOP5Coboundary d 0) (isSubspace_IsOGCoboundary d 0) fMap gMap
      ?_ ?_ ?_ ?_ ?_ ?_).2
    · intro u hu s
      exact ⟨fun α => u (s, α), hu.1 s, fun α => by simp only [fMap, gMap, sub_zero_k]⟩
    · intro u hu hfu s α
      exact mulQ_inj (hu.1 s) (hfu s) α
    · intro v hv hgv
      obtain ⟨h0, hh0, hv0⟩ := hgv (vert0 0)
      have hconst := (isOP5Cocycle_zero_const (fun s α => v (s, α)) hv).1
      have hh0_all : ∀ s : Simplex 0, IsOP5 k (d - 2) s h0 := by
        intro s
        obtain ⟨hs, hhs, hvs⟩ := hgv s
        have heq_mul : ∀ α : Exp6, mulQ h0 α = mulQ hs α := fun α => by
          have h1 : v (vert0 0, α) = mulQ h0 α := by simpa only [gMap, sub_zero_k] using hv0 α
          have h2 : v (s, α) = mulQ hs α := by simpa only [gMap, sub_zero_k] using hvs α
          rw [← h1, ← h2, hconst (vert0 0) s α]
        have heq_h : h0 = hs := funext (mulQ_inj_eq
          (show IsOP5 k (d - 2) sTop h0 from isOP5_of_face_verts hh0 (fun a _ => ⟨a, rfl⟩))
          (show IsOP5 k (d - 2) sTop hs from isOP5_of_face_verts hhs (fun a _ => ⟨a, rfl⟩))
          heq_mul)
        rw [heq_h]; exact hhs
      refine ⟨fun p => h0 p.2, ⟨hh0_all, fun s α => ?_⟩, fun s α => ?_⟩
      · simp only [cechDiff1, altSum, sub_zero_k, sub_self]
      · change v (s, α) - mulQ h0 α = 0
        have h1 : v (vert0 0, α) = mulQ h0 α := by simpa only [gMap, sub_zero_k] using hv0 α
        rw [hconst s (vert0 0) α, h1, sub_self]
    · intro w hw
      have hex_h : ∀ e : Simplex 1, ∃ h : Exp6 → k,
          IsOP5 k (d - 2) e h ∧ ∀ α : Exp6, cechDiff1 (fun t β => w (t, β)) e α = mulQ h α := by
        intro e
        obtain ⟨h, hh, hrel⟩ := hw.2 e
        exact ⟨h, hh, fun α => by simpa only [sub_zero_k] using hrel α⟩
      -- Constructively choose h_e on Fin 6 × Fin 6 (finite type of 1-simplices!)
      have hex_pair : ∀ p : Fin 36, ∃ h : Exp6 → k,
          ∀ (e : Simplex 1), (e.verts 0).val * 6 + (e.verts 1).val = p.val →
            IsOP5 k (d - 2) e h ∧ ∀ α : Exp6, cechDiff1 (fun t β => w (t, β)) e α = mulQ h α := by
        intro p
        by_cases hlt : p.val / 6 < p.val % 6
        · let e : Simplex 1 := edge1 ⟨p.val / 6, by omega⟩ ⟨p.val % 6, by omega⟩ hlt
          obtain ⟨h, hh, hmul⟩ := hex_h e
          refine ⟨h, fun e' he' => ?_⟩
          have heq : e' = e := simplex_ext (funext (fun i => by
            have hv0 : (e'.verts 0).val = p.val / 6 := by have := (e'.verts 1).isLt; omega
            have hv1 : (e'.verts 1).val = p.val % 6 := by have := (e'.verts 1).isLt; omega
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · exact Fin.ext hv0
            · have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
              subst hj; exact Fin.ext hv1))
          rw [heq]; exact ⟨hh, hmul⟩
        · refine ⟨fun _ => 0, fun e' he' => ?_⟩
          have hsm := e'.strictMono 0 1 (by decide)
          have h1 := (e'.verts 1).isLt
          have hdiv : (e'.verts 0).val = p.val / 6 := by omega
          have hmod : (e'.verts 1).val = p.val % 6 := by omega
          omega
      obtain ⟨hArr, hhArr⟩ := fin_exists_choice hex_pair
      let h : Simplex 1 → Exp6 → k := fun e =>
        hArr ⟨(e.verts 0).val * 6 + (e.verts 1).val, by have := (e.verts 0).isLt; have := (e.verts 1).isLt; omega⟩
      have hh_spec : ∀ e : Simplex 1,
          IsOP5 k (d - 2) e (h e) ∧ ∀ α : Exp6, cechDiff1 (fun t β => w (t, β)) e α = mulQ (h e) α :=
        fun e => hhArr ⟨(e.verts 0).val * 6 + (e.verts 1).val, by have := (e.verts 0).isLt; have := (e.verts 1).isLt; omega⟩ e rfl
      have hcoc : IsOP5Cocycle k (d - 2) 1 h := by
        refine ⟨fun e => (hh_spec e).1, fun s α => ?_⟩
        have hdd : cechDiff1 (cechDiff1 (fun t β => w (t, β))) s α = 0 :=
          cechDiff1_cechDiff1 (fun t β => w (t, β)) s α
        have hmul0 : ∀ β : Exp6, mulQ (cechDiff1 h s) β = 0 := by
          intro β
          rw [← cechDiff1_mulQ h s β]
          have hcongr : cechDiff1 (fun t γ => mulQ (h t) γ) s β =
              cechDiff1 (cechDiff1 (fun t γ => w (t, γ))) s β := by
            simp only [cechDiff1, altSum_eq_finSum_signPow]
            exact finSum_congr (fun j => by
              have hj := (hh_spec (s.face j)).2 β
              simp only [cechDiff1, altSum_eq_finSum_signPow] at hj
              rw [hj])
          rw [hcongr]; exact cechDiff1_cechDiff1 (fun t γ => w (t, γ)) s β
        have hOP : IsOP5 k (d - 2) s (cechDiff1 h s) := by
          change IsOP5 k (d - 2) s (fun α => altSum (fun j : Fin 3 => h (s.face j) α))
          simp only [altSum_eq_finSum_signPow]
          exact isOP5_linComb (fun j : Fin 3 => signPow j.val) (fun j =>
            isOP5_of_face_verts (hh_spec (s.face j)).1 (fun a ⟨t, ht⟩ => ⟨_, ht⟩))
        exact mulQ_inj hOP hmul0 α
      have hcob : IsOP5Coboundary k (d - 2) 1 h := by
        have h0 := (hasDim_zero_iff).mp
          ((hasCohomDim1_iff_hasDim _ _ 0).mp (by
            have h := cohom_OP5 (k := k) 1 (d - 2)
            have hdim0 : dimOP5 1 (d - 2) = 0 := rfl
            rw [hdim0] at h; exact h))
        exact h0 (fun p => h p.1 p.2) hcoc
      obtain ⟨b, hbOP, hcb⟩ := hcob
      refine ⟨fun p => w p - mulQ (b p.1) p.2, ⟨fun s => isOP5_sub (hw.1 s) (isOP5_mulQ (hbOP s)), fun s α => ?_⟩, fun s => ?_⟩
      · have hsub : cechDiff1 (fun t β => w (t, β) - mulQ (b t) β) s α =
            cechDiff1 (fun t β => w (t, β)) s α - cechDiff1 (fun t β => mulQ (b t) β) s α := by
          simp only [cechDiff1, altSum_eq_finSum_signPow, ← finSum_sub]
          exact finSum_congr (fun j => mul_sub _ _ _)
        rw [hsub, cechDiff1_mulQ b s α, (hh_spec s).2 α]
        have heq : h s = cechDiff1 b s := funext (hcb s)
        rw [heq, sub_self]
      · refine ⟨b s, hbOP s, fun α => ?_⟩
        change (w (s, α) - (w (s, α) - mulQ (b s) α)) - 0 = mulQ (b s) α
        rw [sub_zero_k, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg,
            add_comm (mulQ (b s) α) (-(w (s, α))), ← add_assoc, add_neg_cancel, zero_add]
    · exact (hasCohomDim1_iff_hasDim _ _ _).mp (cohom_OP5 0 (d - 2))
    · exact (hasCohomDim1_iff_hasDim _ _ _).mp (cohom_OP5 0 d)
  · cases i with
    | zero => exact absurd rfl hi0
    | succ q =>
      by_cases hq3 : q < 3
      · -- i = q + 1 ∈ {1, 2, 3}: H^i(G, O_G(d)) = 0
        have hdim0 : dimO (q + 1) d = 0 := by
          unfold dimO
          have h1 : ¬ (q + 1 = 0 ∧ 0 ≤ d) := by omega
          have h2 : ¬ (q + 1 = 4 ∧ d ≤ -4) := by omega
          simp only [h1, h2, ↓reduceIte]
        rw [hdim0, hasCohomDim1_iff_hasDim]
        rw [hasDim_zero_iff]
        intro w hw
        -- Choose h_s on Simplex (q + 2) via finite encoding (since q + 2 ≤ 4 < 6)
        -- Actually encode Simplex (q + 2) into Fin (6 ^ (q + 3)) via base-6!
        have hex_h : ∀ s : Simplex (q + 2), ∃ h : Exp6 → k,
            IsOP5 k (d - 2) s h ∧ ∀ α : Exp6, cechDiff1 (fun t β => w (t, β)) s α = mulQ h α := by
          intro s
          obtain ⟨h, hh, hrel⟩ := hw.2 s
          exact ⟨h, hh, fun α => by simpa only [sub_zero_k] using hrel α⟩
        have hencode_lt : ∀ {m : Nat} (f : Fin m → Fin 6), encodeSimplex f < 6 ^ m := by
          intro m
          induction m with
          | zero => intro _; simp only [encodeSimplex]; decide
          | succ m ih =>
            intro f
            simp only [encodeSimplex, Nat.pow_succ]
            have h0 := (f 0).isLt
            have hr := ih (fun i => f i.succ)
            omega
        have hdec_enc : ∀ {m : Nat} (f : Fin m → Fin 6), decodeSimplex m (encodeSimplex f) = f := by
          intro m
          induction m with
          | zero => intro f; funext i; exact Fin.elim0 i
          | succ m ih =>
            intro f; funext i
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · simp only [decodeSimplex, encodeSimplex, Fin.val_zero, ↓reduceDIte]
              apply Fin.ext; dsimp; have h0 := (f 0).isLt; rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
            · have hne : j.succ.val ≠ 0 := Nat.succ_ne_zero j.val
              simp only [decodeSimplex, encodeSimplex, hne, ↓reduceDIte]
              have hdiv : ((f 0).val + 6 * encodeSimplex (fun t => f t.succ)) / 6 = encodeSimplex (fun t => f t.succ) := by
                have := (f 0).isLt; omega
              rw [hdiv, ih]
              exact congrArg f (Fin.ext (by simp [Fin.val_succ]))
        have hdec_mono : ∀ (m : Nat) (n : Nat),
            Decidable (∀ a b : Fin m, a.val < b.val → (decodeSimplex m n a).val < (decodeSimplex m n b).val) :=
          fun _ _ => inferInstance
        have hex_code : ∀ code : Fin (6 ^ (q + 3)), ∃ h : Exp6 → k,
            ∀ s : Simplex (q + 2), encodeSimplex s.verts = code.val →
              IsOP5 k (d - 2) s h ∧ ∀ α : Exp6, cechDiff1 (fun t β => w (t, β)) s α = mulQ h α := by
          intro code
          by_cases hm : ∀ a b : Fin (q + 3), a.val < b.val → (decodeSimplex (q + 3) code.val a).val < (decodeSimplex (q + 3) code.val b).val
          · let s₀ : Simplex (q + 2) := ⟨decodeSimplex (q + 3) code.val, hm⟩
            obtain ⟨h, hh, hmul⟩ := hex_h s₀
            refine ⟨h, fun s hs => ?_⟩
            have heq : s = s₀ := simplex_ext (by change s.verts = decodeSimplex (q + 3) code.val; rw [← hs, hdec_enc])
            rw [heq]; exact ⟨hh, hmul⟩
          · refine ⟨fun _ => 0, fun s hs => ?_⟩
            exfalso; apply hm
            intro a b hab
            have hdeq : decodeSimplex (q + 3) code.val = s.verts := by rw [← hs, hdec_enc]
            rw [hdeq]; exact s.strictMono a b hab
        obtain ⟨hArr, hhArr⟩ := fin_exists_choice hex_code
        let h : Simplex (q + 2) → Exp6 → k := fun s => hArr ⟨encodeSimplex s.verts, hencode_lt s.verts⟩
        have hh_spec : ∀ s : Simplex (q + 2),
            IsOP5 k (d - 2) s (h s) ∧ ∀ α : Exp6, cechDiff1 (fun t β => w (t, β)) s α = mulQ (h s) α :=
          fun s => hhArr ⟨encodeSimplex s.verts, hencode_lt s.verts⟩ s rfl
        have hcoc : IsOP5Cocycle k (d - 2) (q + 2) h := by
          refine ⟨fun s => (hh_spec s).1, fun s α => ?_⟩
          have hmul0 : ∀ β : Exp6, mulQ (cechDiff1 h s) β = 0 := by
            intro β
            rw [← cechDiff1_mulQ h s β]
            have hcongr : cechDiff1 (fun t γ => mulQ (h t) γ) s β =
                cechDiff1 (cechDiff1 (fun t γ => w (t, γ))) s β := by
              simp only [cechDiff1, altSum_eq_finSum_signPow]
              exact finSum_congr (fun j => by
                have hj := (hh_spec (s.face j)).2 β
                simp only [cechDiff1, altSum_eq_finSum_signPow] at hj
                rw [hj])
            rw [hcongr]; exact cechDiff1_cechDiff1 (fun t γ => w (t, γ)) s β
          have hOP : IsOP5 k (d - 2) s (cechDiff1 h s) := by
            change IsOP5 k (d - 2) s (fun α => altSum (fun j : Fin (q + 4) => h (s.face j) α))
            simp only [altSum_eq_finSum_signPow]
            exact isOP5_linComb (fun j : Fin (q + 4) => signPow j.val) (fun j =>
              isOP5_of_face_verts (hh_spec (s.face j)).1 (fun a ⟨t, ht⟩ => ⟨_, ht⟩))
          exact mulQ_inj hOP hmul0 α
        have hcob : IsOP5Coboundary k (d - 2) (q + 2) h := by
          have h0 := (hasDim_zero_iff).mp
            ((hasCohomDim1_iff_hasDim _ _ 0).mp (by
              have hc := cohom_OP5 (k := k) (q + 2) (d - 2)
              have hdim0' : dimOP5 (q + 2) (d - 2) = 0 := by
                simp only [dimOP5]
                have h1 : ¬ (q + 2 = 0 ∧ 0 ≤ d - 2) := by omega
                have h2 : ¬ (q + 2 = 5 ∧ d - 2 ≤ -6) := by omega
                simp only [h1, h2, ↓reduceIte]
              rw [hdim0'] at hc; exact hc))
          exact h0 (fun p => h p.1 p.2) hcoc
        obtain ⟨b, hbOP, hcb⟩ := hcob
        have hw'_coc : IsOP5Cocycle k d (q + 1) (fun s α => w (s, α) - mulQ (b s) α) := by
          refine ⟨fun s => isOP5_sub (hw.1 s) (isOP5_mulQ (hbOP s)), fun s α => ?_⟩
          have hsub : cechDiff1 (fun t β => w (t, β) - mulQ (b t) β) s α =
              cechDiff1 (fun t β => w (t, β)) s α - cechDiff1 (fun t β => mulQ (b t) β) s α := by
            simp only [cechDiff1, altSum_eq_finSum_signPow, ← finSum_sub]
            exact finSum_congr (fun j => mul_sub _ _ _)
          rw [hsub, cechDiff1_mulQ b s α, (hh_spec s).2 α]
          have heq : h s = cechDiff1 b s := funext (hcb s)
          rw [heq, sub_self]
        have hw'_cob : IsOP5Coboundary k d (q + 1) (fun s α => w (s, α) - mulQ (b s) α) := by
          have h0 := (hasDim_zero_iff).mp
            ((hasCohomDim1_iff_hasDim _ _ 0).mp (by
              have hc := cohom_OP5 (k := k) (q + 1) d
              have hdim0' : dimOP5 (q + 1) d = 0 := by
                simp only [dimOP5]
                have h1 : ¬ (q + 1 = 0 ∧ 0 ≤ d) := by omega
                have h2 : ¬ (q + 1 = 5 ∧ d ≤ -6) := by omega
                simp only [h1, h2, ↓reduceIte]
              rw [hdim0'] at hc; exact hc))
          exact h0 (fun p => w p - mulQ (b p.1) p.2) hw'_coc
        obtain ⟨u, huOP, hcu⟩ := hw'_cob
        refine ⟨u, huOP, fun s => ⟨b s, hbOP s, fun α => ?_⟩⟩
        have h1 : w (s, α) - mulQ (b s) α = cechDiff1 u s α := hcu s α
        calc w (s, α) - cechDiff1 u s α
            = (w (s, α) - mulQ (b s) α) + mulQ (b s) α - cechDiff1 u s α := by
              rw [sub_add_cancel]
          _ = cechDiff1 u s α + mulQ (b s) α - cechDiff1 u s α := by rw [h1]
          _ = mulQ (b s) α := by
              rw [add_comm, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
      · by_cases hq3_eq : q = 3
        · -- i = 4: graph-lift exact sequence 0 → H^4(G, O_G(d)) → H^5(ℙ⁵, O(d-2)) → H^5(ℙ⁵, O(d)) → 0
          subst hq3_eq
          have hdim_eq : dimO 4 d = dimOP5 5 (d - 2) - dimOP5 5 d := by
            simp only [dimO, dimOP5]
            have h40 : ¬ (4 = 0 ∧ 0 ≤ d) := by omega
            have h50 : ¬ (5 = 0 ∧ 0 ≤ d - 2) := by omega
            have h50' : ¬ (5 = 0 ∧ 0 ≤ d) := by omega
            simp only [h40, h50, h50', ↓reduceIte]
            by_cases hd4 : d ≤ -4
            · have hd2 : d - 2 ≤ -6 := by omega
              simp only [hd4, hd2, and_self, ↓reduceIte]
              have h1 : (-(d - 2) - 1).toNat = (-d + 1).toNat := by omega
              rw [h1]
              by_cases hd6 : d ≤ -6
              · simp only [hd6, and_self, ↓reduceIte]
              · simp only [hd6, and_false, ↓reduceIte]
                have hlt : (-d - 1).toNat < 5 := by omega
                rw [binom_lt (-d - 1).toNat 5 hlt]
            · have hd2 : ¬ (d - 2 ≤ -6) := by omega
              have hd6 : ¬ (d ≤ -6) := by omega
              simp only [hd4, hd2, hd6, and_false, ↓reduceIte]
          rw [hdim_eq, hasCohomDim1_iff_hasDim]
          let ιL := (Simplex 4 × Exp6) ⊕ (Simplex 5 × Exp6)
          let Z_lift : (ιL → k) → Prop := fun wh =>
            (∀ s : Simplex 4, IsOP5 k d s (fun α => wh (Sum.inl (s, α)))) ∧
            (∀ s : Simplex 5, IsOP5 k (d - 2) s (fun α => wh (Sum.inr (s, α)))) ∧
            (∀ s : Simplex 5, ∀ α : Exp6,
              cechDiff1 (fun t β => wh (Sum.inl (t, β))) s α = mulQ (fun β => wh (Sum.inr (s, β))) α)
          let B_lift : (ιL → k) → Prop := fun wh =>
            Z_lift wh ∧ IsOGCoboundary k d 4 (fun s α => wh (Sum.inl (s, α)))
          let Z2 : (Simplex 5 × Exp6 → k) → Prop := fun f => IsOP5Cocycle k (d - 2) 5 (fun s α => f (s, α))
          let B2 : (Simplex 5 × Exp6 → k) → Prop := fun f => IsOP5Coboundary k (d - 2) 5 (fun s α => f (s, α))
          let Z3 : (Simplex 5 × Exp6 → k) → Prop := fun f => IsOP5Cocycle k d 5 (fun s α => f (s, α))
          let B3 : (Simplex 5 × Exp6 → k) → Prop := fun f => IsOP5Coboundary k d 5 (fun s α => f (s, α))
          have hZ_lift : IsSubspace k Z_lift :=
            ⟨⟨fun s => isOP5_zero d s, fun s => isOP5_zero (d - 2) s, fun s α => by
                simp only [cechDiff1, altSum_eq_finSum_signPow, mulQ, sub_zero_k, add_zero]
                exact (finSum_congr (fun _ => mul_zero _)).trans (finSum_zero _)⟩,
             fun f g hf hg =>
               ⟨fun s => isOP5_add (hf.1 s) (hg.1 s), fun s => isOP5_add (hf.2.1 s) (hg.2.1 s), fun s α => by
                  have h1 : cechDiff1 (fun t β => f (Sum.inl (t, β)) + g (Sum.inl (t, β))) s α =
                      cechDiff1 (fun t β => f (Sum.inl (t, β))) s α +
                      cechDiff1 (fun t β => g (Sum.inl (t, β))) s α := by
                    simp only [cechDiff1, altSum_eq_finSum_signPow, ← finSum_add]
                    exact finSum_congr (fun j => mul_add _ _ _)
                  rw [h1, hf.2.2 s α, hg.2.2 s α, ← mulQ_add]⟩,
             fun a f hf =>
               ⟨fun s => isOP5_smul a (hf.1 s), fun s => isOP5_smul a (hf.2.1 s), fun s α => by
                  have h1 : cechDiff1 (fun t β => a * f (Sum.inl (t, β))) s α =
                      a * cechDiff1 (fun t β => f (Sum.inl (t, β))) s α := by
                    simp only [cechDiff1, altSum_eq_finSum_signPow, ← finSum_mul_left]
                    exact finSum_congr (fun j => mul_left_comm_k _ _ _)
                  rw [h1, hf.2.2 s α, ← mulQ_smul]⟩⟩
          have hsim4_eq : ∀ s : Simplex 4, ∃ j : Fin 6, s = sTop.face j := by
            intro s
            obtain ⟨j, hj⟩ := simplex_lt5_misses (by omega) s
            refine ⟨j, ?_⟩
            have hins := insertVert_face_eq_self sTop j j rfl
            have htop : insertVert s j hj = sTop := simplex5_eq_sTop (insertVert s j hj)
            have hcl : countLt s j = j.val := by
              have hv := congrArg (fun x : Simplex 5 => x.verts ⟨countLt s j, by have := countLt_le s j; omega⟩) htop
              have hnotlt : ¬ (countLt s j < countLt s j) := Nat.lt_irrefl _
              dsimp only [insertVert, sTop] at hv
              rw [dif_neg hnotlt, dif_pos rfl] at hv
              exact (congrArg Fin.val hv).symm
            have hface := insertVert_face_self s j hj
            rw [htop] at hface
            have hjeq : (⟨countLt s j, by have := countLt_le s j; omega⟩ : Fin 6) = j := Fin.ext hcl
            rw [hjeq] at hface
            exact hface.symm
          let missVert (s : Simplex 4) : Fin 6 :=
            if ¬ s.hasVert 0 then 0
            else if ¬ s.hasVert 1 then 1
            else if ¬ s.hasVert 2 then 2
            else if ¬ s.hasVert 3 then 3
            else if ¬ s.hasVert 4 then 4
            else 5
          have hmiss : ∀ s : Simplex 4, s = sTop.face (missVert s) := by
            intro s
            obtain ⟨j, hj⟩ := hsim4_eq s
            have hnot_j : ¬ s.hasVert j := by rw [hj]; exact face_self_not_hasVert sTop j j rfl
            have hhas_ne : ∀ a : Fin 6, a ≠ j → s.hasVert a := by
              intro a hne; rw [hj]; exact face_hasVert_of_ne sTop a a j rfl (Ne.symm hne)
            have hmeq : missVert s = j := by
              dsimp only [missVert]
              by_cases h0 : ¬ s.hasVert 0
              · rw [if_pos h0]
                by_cases hj0 : (0 : Fin 6) = j
                · exact hj0
                · exact absurd (hhas_ne 0 hj0) h0
              · rw [if_neg h0]
                by_cases h1 : ¬ s.hasVert 1
                · rw [if_pos h1]
                  by_cases hj1 : (1 : Fin 6) = j
                  · exact hj1
                  · exact absurd (hhas_ne 1 hj1) h1
                · rw [if_neg h1]
                  by_cases h2 : ¬ s.hasVert 2
                  · rw [if_pos h2]
                    by_cases hj2 : (2 : Fin 6) = j
                    · exact hj2
                    · exact absurd (hhas_ne 2 hj2) h2
                  · rw [if_neg h2]
                    by_cases h3 : ¬ s.hasVert 3
                    · rw [if_pos h3]
                      by_cases hj3 : (3 : Fin 6) = j
                      · exact hj3
                      · exact absurd (hhas_ne 3 hj3) h3
                    · rw [if_neg h3]
                      by_cases h4 : ¬ s.hasVert 4
                      · rw [if_pos h4]
                        by_cases hj4 : (4 : Fin 6) = j
                        · exact hj4
                        · exact absurd (hhas_ne 4 hj4) h4
                      · rw [if_neg h4]
                        have h5 : (5 : Fin 6) = j :=
                          fin6_cases_lem (P := fun a => ¬ s.hasVert a → (5 : Fin 6) = a)
                            (fun h => absurd h h0) (fun h => absurd h h1)
                            (fun h => absurd h h2) (fun h => absurd h h3)
                            (fun h => absurd h h4) (fun _ => rfl) j hnot_j
                        exact h5
            rw [hmeq]; exact hj
          let pi2 : LinMap k Z_lift B_lift Z2 B2 :=
            { fn := fun wh p => wh (Sum.inr p)
              map_add := fun _ _ _ => rfl
              map_smul := fun _ _ _ => rfl
              map_Z := fun wh hwh => ⟨hwh.2.1, fun s => False.elim (simplex_ge_six_empty (q := 6) (by omega) s)⟩
              map_B := fun wh ⟨hwhZ, ⟨u, huOP, hcu⟩⟩ => by
                have hcu' : ∀ j : Fin 6, ∃ b : Exp6 → k,
                    IsOP5 k (d - 2) (sTop.face j) b ∧
                    ∀ α : Exp6, wh (Sum.inl (sTop.face j, α)) - cechDiff1 u (sTop.face j) α = mulQ b α :=
                  fun j => hcu (sTop.face j)
                obtain ⟨bArr, hbArr⟩ := fin_exists_choice hcu'
                let b : Simplex 4 → Exp6 → k := fun s => bArr (missVert s)
                have hbOP : ∀ s : Simplex 4, IsOP5 k (d - 2) s (b s) := fun s => by
                  have h1 := (hbArr (missVert s)).1
                  rw [← hmiss s] at h1; exact h1
                have hb_rel : ∀ s : Simplex 4, ∀ α : Exp6,
                    wh (Sum.inl (s, α)) - cechDiff1 u s α = mulQ (b s) α := fun s α => by
                  have h1 := (hbArr (missVert s)).2 α
                  rw [← hmiss s] at h1; exact h1
                refine ⟨b, hbOP, fun s α => ?_⟩
                have hmul_eq : ∀ β : Exp6, mulQ (fun γ => wh (Sum.inr (s, γ))) β = mulQ (cechDiff1 b s) β := by
                  intro β
                  rw [← hwhZ.2.2 s β, ← cechDiff1_mulQ b s β]
                  have hdiff0 : cechDiff1 (fun t γ => wh (Sum.inl (t, γ))) s β - cechDiff1 (fun t γ => mulQ (b t) γ) s β = 0 := by
                    have hsub : cechDiff1 (fun t γ => wh (Sum.inl (t, γ))) s β - cechDiff1 (fun t γ => mulQ (b t) γ) s β =
                        cechDiff1 (fun t γ => wh (Sum.inl (t, γ)) - mulQ (b t) γ) s β := by
                      simp only [cechDiff1, altSum_eq_finSum_signPow, ← finSum_sub]
                      exact finSum_congr (fun j => (mul_sub _ _ _).symm)
                    rw [hsub]
                    have hcongr : cechDiff1 (fun t γ => wh (Sum.inl (t, γ)) - mulQ (b t) γ) s β =
                        cechDiff1 (cechDiff1 u) s β := by
                      simp only [cechDiff1, altSum_eq_finSum_signPow]
                      exact finSum_congr (fun j => by
                        congr 1
                        have h := hb_rel (s.face j) β
                        rw [← h]; exact (sub_sub_cancel_k _ _).trans (by simp only [cechDiff1, altSum_eq_finSum_signPow]))
                    rw [hcongr]; exact cechDiff1_cechDiff1 u s β
                  calc cechDiff1 (fun t γ => wh (Sum.inl (t, γ))) s β
                      = (cechDiff1 (fun t γ => wh (Sum.inl (t, γ))) s β - cechDiff1 (fun t γ => mulQ (b t) γ) s β) +
                        cechDiff1 (fun t γ => mulQ (b t) γ) s β := by
                        rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
                    _ = 0 + cechDiff1 (fun t γ => mulQ (b t) γ) s β := by rw [hdiff0]
                    _ = cechDiff1 (fun t γ => mulQ (b t) γ) s β := zero_add _
                have hOP_cb : IsOP5 k (d - 2) s (cechDiff1 b s) := by
                  change IsOP5 k (d - 2) s (fun α => altSum (fun j : Fin 6 => b (s.face j) α))
                  simp only [altSum_eq_finSum_signPow]
                  exact isOP5_linComb (fun j : Fin 6 => signPow j.val) (fun j =>
                    isOP5_of_face_verts (hbOP (s.face j)) (fun a ⟨t, ht⟩ => ⟨_, ht⟩))
                exact mulQ_inj_eq (hwhZ.2.1 s) hOP_cb hmul_eq α }
          let mulQMap : LinMap k Z2 B2 Z3 B3 :=
            { fn := fun h p => mulQ (fun α => h (p.1, α)) p.2
              map_add := fun u v ⟨s, α⟩ => mulQ_add (fun β => u (s, β)) (fun β => v (s, β)) α
              map_smul := fun a u ⟨s, α⟩ => mulQ_smul a (fun β => u (s, β)) α
              map_Z := fun u hu => ⟨fun s => isOP5_mulQ (hu.1 s), fun s => False.elim (simplex_ge_six_empty (q := 6) (by omega) s)⟩
              map_B := fun u ⟨b, hbOP, hcb⟩ =>
                ⟨fun s α => mulQ (b s) α, fun s => isOP5_mulQ (hbOP s), fun s α => by
                  change mulQ (fun β => u (s, β)) α = _
                  rw [cechDiff1_mulQ b s α]
                  have heq : (fun β => u (s, β)) = cechDiff1 b s := funext (hcb s)
                  rw [heq]⟩ }
          have hdim_lift : HasDim k Z_lift B_lift (dimOP5 5 (d - 2) - dimOP5 5 d) := by
            refine (hasDim_ses_left hZ_lift (isSubspace_IsOP5Cocycle (d - 2) 5)
              (isSubspace_IsOP5Coboundary (d - 2) 5) (isSubspace_IsOP5Coboundary d 5) pi2 mulQMap
              ?_ ?_ ?_ ?_ ?_ ?_).2
            · intro wh hwh
              exact ⟨fun s α => wh (Sum.inl (s, α)), hwh.1, fun s α => (hwh.2.2 s α).symm⟩
            · intro wh hwh ⟨b, hbOP, hcb⟩
              refine ⟨hwh, ?_⟩
              have hw'_coc : IsOP5Cocycle k d 4 (fun s α => wh (Sum.inl (s, α)) - mulQ (b s) α) := by
                refine ⟨fun s => isOP5_sub (hwh.1 s) (isOP5_mulQ (hbOP s)), fun s α => ?_⟩
                have hsub : cechDiff1 (fun t β => wh (Sum.inl (t, β)) - mulQ (b t) β) s α =
                    cechDiff1 (fun t β => wh (Sum.inl (t, β))) s α - cechDiff1 (fun t β => mulQ (b t) β) s α := by
                  simp only [cechDiff1, altSum_eq_finSum_signPow, ← finSum_sub]
                  exact finSum_congr (fun j => mul_sub _ _ _)
                rw [hsub, cechDiff1_mulQ b s α, hwh.2.2 s α]
                have heq : (fun β => wh (Sum.inr (s, β))) = cechDiff1 b s := funext (hcb s)
                rw [heq, sub_self]
              have hw'_cob : IsOP5Coboundary k d 4 (fun s α => wh (Sum.inl (s, α)) - mulQ (b s) α) := by
                have h0 := (hasDim_zero_iff).mp
                  ((hasCohomDim1_iff_hasDim _ _ 0).mp (by
                    have hc := cohom_OP5 (k := k) 4 d
                    have hdim0' : dimOP5 4 d = 0 := rfl
                    rw [hdim0'] at hc; exact hc))
                exact h0 (fun p => wh (Sum.inl p) - mulQ (b p.1) p.2) hw'_coc
              obtain ⟨u, huOP, hcu⟩ := hw'_cob
              refine ⟨u, huOP, fun s => ⟨b s, hbOP s, fun α => ?_⟩⟩
              have h1 : wh (Sum.inl (s, α)) - mulQ (b s) α = cechDiff1 u s α := hcu s α
              calc wh (Sum.inl (s, α)) - cechDiff1 u s α
                  = (wh (Sum.inl (s, α)) - mulQ (b s) α) + mulQ (b s) α - cechDiff1 u s α := by
                    rw [sub_add_cancel]
                _ = cechDiff1 u s α + mulQ (b s) α - cechDiff1 u s α := by rw [h1]
                _ = mulQ (b s) α := by
                    rw [add_comm, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
            · intro h hh ⟨w, hwOP, hcw⟩
              let wh : ιL → k := fun
                | Sum.inl (s, α) => w s α
                | Sum.inr (s, α) => h (s, α)
              refine ⟨wh, ⟨hwOP, hh.1, fun s α => (hcw s α).symm⟩, ?_⟩
              exact ⟨fun _ _ => 0, fun s => isOP5_zero (d - 2) s, fun s α => by
                simp only [pi2, wh, sub_self, cechDiff1, altSum_eq_finSum_signPow]
                exact ((finSum_congr (fun _ => mul_zero _)).trans (finSum_zero _)).symm⟩
            · intro f hf
              obtain ⟨h, hh, hneg⟩ := mulQ_surj_neg (hf.1 sTop)
              refine ⟨fun p => h p.2, ⟨fun s => by rw [simplex5_eq_sTop s]; exact hh,
                fun s => False.elim (simplex_ge_six_empty (q := 6) (by omega) s)⟩, ?_⟩
              have hdiff_coc : IsOP5Cocycle k d 5 (fun s α => f (s, α) - mulQ h α) :=
                ⟨fun s => by rw [simplex5_eq_sTop s]; exact isOP5_sub (hf.1 sTop) (isOP5_mulQ hh),
                 fun s => False.elim (simplex_ge_six_empty (q := 6) (by omega) s)⟩
              exact isOP5Coboundary_of_neg_zero _ hdiff_coc (fun s α hαneg => by
                rw [simplex5_eq_sTop s]; exact hneg α hαneg)
            · exact (hasCohomDim1_iff_hasDim _ _ _).mp (cohom_OP5 5 (d - 2))
            · exact (hasCohomDim1_iff_hasDim _ _ _).mp (cohom_OP5 5 d)
          let pi1 : LinMap k Z_lift B_lift
              (fun f : Simplex 4 × Exp6 → k => IsOGCocycle k d 4 (fun s α => f (s, α)))
              (fun f : Simplex 4 × Exp6 → k => IsOGCoboundary k d 4 (fun s α => f (s, α))) :=
            { fn := fun wh p => wh (Sum.inl p)
              map_add := fun _ _ _ => rfl
              map_smul := fun _ _ _ => rfl
              map_Z := fun wh hwh => ⟨hwh.1, fun s => ⟨fun α => wh (Sum.inr (s, α)), hwh.2.1 s,
                fun α => by rw [sub_zero_k]; exact hwh.2.2 s α⟩⟩
              map_B := fun _ hwh => hwh.2 }
          refine hasDim_of_iso hZ_lift (isSubspace_IsOGCoboundary d 4) pi1
            (fun wh hwh hcob => ⟨hwh, hcob⟩) (fun w hw => ?_) hdim_lift
          obtain ⟨h, hh, hrel⟩ := hw.2 sTop
          let wh : ιL → k := fun
            | Sum.inl p => w p
            | Sum.inr (_, α) => h α
          refine ⟨wh, ⟨hw.1, fun s => by rw [simplex5_eq_sTop s]; exact hh, fun s α => ?_⟩, ?_⟩
          · rw [simplex5_eq_sTop s]
            simpa only [sub_zero_k] using hrel α
          · refine ⟨fun _ _ => 0, fun s => isOP5_zero d s, fun s => ?_⟩
            have h0 : (fun α => w (s, α) - pi1.fn wh (s, α)) = fun _ => 0 := funext (fun α => sub_self _)
            have hc0 : cechDiff1 (fun (_ : Simplex 3) (_ : Exp6) => (0 : k)) s = fun _ => 0 := by
              funext α; simp only [cechDiff1, altSum_eq_finSum_signPow]
              exact (finSum_congr (fun _ => mul_zero _)).trans (finSum_zero _)
            change IsOGRel k d s (fun α => w (s, α) - pi1.fn wh (s, α)) (cechDiff1 (fun _ _ => 0) s)
            rw [h0, hc0]; exact isOGRel_refl d s _
        · -- i ≥ 5
          by_cases hq4_eq : q = 4
          · -- i = 5: H^5(G, O_G(d)) = 0
            subst hq4_eq
            have hdim0 : dimO 5 d = 0 := by simp [dimO]
            rw [hdim0, hasCohomDim1_iff_hasDim]
            rw [hasDim_zero_iff]
            intro w hw
            obtain ⟨h, hh, hneg⟩ := mulQ_surj_neg (hw.1 sTop)
            have hcoc : IsOP5Cocycle k d 5 (fun s α => w (s, α) - mulQ h α) :=
              ⟨fun s => by
                rw [simplex5_eq_sTop s]
                exact isOP5_sub (hw.1 sTop) (isOP5_mulQ hh),
               fun s => False.elim (simplex_ge_six_empty (q := 6) (by omega) s)⟩
            have hcob := isOP5Coboundary_of_neg_zero _ hcoc (fun s α hαneg => by
              rw [simplex5_eq_sTop s]; exact hneg α hαneg)
            obtain ⟨b, hbOP, hcb⟩ := hcob
            refine ⟨b, hbOP, fun s => ?_⟩
            rw [simplex5_eq_sTop s]
            refine ⟨h, hh, fun α => ?_⟩
            have h1 : w (sTop, α) - mulQ h α = cechDiff1 b sTop α := hcb sTop α
            calc w (sTop, α) - cechDiff1 b sTop α
                = (w (sTop, α) - mulQ h α) + mulQ h α - cechDiff1 b sTop α := by
                  rw [sub_add_cancel]
              _ = cechDiff1 b sTop α + mulQ h α - cechDiff1 b sTop α := by rw [h1]
              _ = mulQ h α := by
                  rw [add_comm, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
          · -- i ≥ 6: Simplex i is empty
            have hdim0 : dimO (q + 1) d = 0 := by
              unfold dimO
              have h1 : ¬ (q + 1 = 0 ∧ 0 ≤ d) := by omega
              have h2 : ¬ (q + 1 = 4 ∧ d ≤ -4) := by omega
              simp only [h1, h2, ↓reduceIte]
            rw [hdim0, hasCohomDim1_iff_hasDim]
            rw [hasDim_zero_iff]
            intro _ _
            exact ⟨fun _ _ => 0, fun s => isOP5_zero d s,
              fun s => False.elim (simplex_ge_six_empty (q := q + 1) (by omega) s)⟩


/-! ## Section 5: Rank-4 Cohomology `𝒪_G(d)⁴` and Unified Plücker Long Exact Sequence -/

private def IsOG4Cocycle (k : Type) [Field k] (d : Int) (q : Nat)
    (c : Simplex q → Fin 4 → Exp6 → k) : Prop :=
  (∀ s : Simplex q, ∀ r : Fin 4, IsOP5 k d s (c s r)) ∧
  (∀ s : Simplex (q + 1), ∀ r : Fin 4, IsOGRel k d s (cechDiff4 c s r) (fun _ => 0))

private def IsOG4Coboundary (k : Type) [Field k] (d : Int) :
    ∀ (q : Nat), (Simplex q → Fin 4 → Exp6 → k) → Prop
  | 0, c => ∀ s : Simplex 0, ∀ r : Fin 4, IsOGRel k d s (c s r) (fun _ => 0)
  | q + 1, c =>
    ∃ b : Simplex q → Fin 4 → Exp6 → k,
      (∀ s : Simplex q, ∀ r : Fin 4, IsOP5 k d s (b s r)) ∧
      (∀ s : Simplex (q + 1), ∀ r : Fin 4, IsOGRel k d s (c s r) (cechDiff4 b s r))

private lemma cechDiff4_zero {k : Type} [Field k] {q : Nat} (s : Simplex (q + 1)) (r : Fin 4) :
    cechDiff4 (fun (_ : Simplex q) (_ : Fin 4) (_ : Exp6) => (0 : k)) s r = fun _ => 0 := by
  funext α; simp only [cechDiff4, altSum_eq_finSum_signPow]
  exact (finSum_congr (fun _ => mul_zero _)).trans (finSum_zero _)

private lemma cechDiff4_add {k : Type} [Field k] {q : Nat}
    (c₁ c₂ : Simplex q → Fin 4 → Exp6 → k) (s : Simplex (q + 1)) (r : Fin 4) (α : Exp6) :
    cechDiff4 (fun t r' β => c₁ t r' β + c₂ t r' β) s r α =
      cechDiff4 c₁ s r α + cechDiff4 c₂ s r α := by
  simp only [cechDiff4, altSum_eq_finSum_signPow, ← finSum_add]
  exact finSum_congr (fun j => mul_add _ _ _)

private lemma cechDiff4_sub {k : Type} [Field k] {q : Nat}
    (c₁ c₂ : Simplex q → Fin 4 → Exp6 → k) (s : Simplex (q + 1)) (r : Fin 4) (α : Exp6) :
    cechDiff4 (fun t r' β => c₁ t r' β - c₂ t r' β) s r α =
      cechDiff4 c₁ s r α - cechDiff4 c₂ s r α := by
  simp only [cechDiff4, altSum_eq_finSum_signPow, ← finSum_sub]
  exact finSum_congr (fun j => mul_sub _ _ _)

private lemma cechDiff4_smul {k : Type} [Field k] {q : Nat} (a : k)
    (c : Simplex q → Fin 4 → Exp6 → k) (s : Simplex (q + 1)) (r : Fin 4) (α : Exp6) :
    cechDiff4 (fun t r' β => a * c t r' β) s r α = a * cechDiff4 c s r α := by
  simp only [cechDiff4, altSum_eq_finSum_signPow, ← finSum_mul_left]
  exact finSum_congr (fun j => mul_left_comm_k _ _ _)

private lemma isSubspace_IsOG4Cocycle {k : Type} [Field k] (d : Int) (q : Nat) :
    IsSubspace k (fun f : (Simplex q × Fin 4) × Exp6 → k => IsOG4Cocycle k d q (fun s r α => f ((s, r), α))) :=
  ⟨⟨fun s _ => isOP5_zero d s, fun s r => by rw [cechDiff4_zero]; exact isOGRel_refl d s _⟩,
   fun f g hf hg => ⟨fun s r => isOP5_add (hf.1 s r) (hg.1 s r), fun s r => by
     have h := isOGRel_add (hf.2 s r) (hg.2 s r)
     have heq : cechDiff4 (fun t r' β => f ((t, r'), β) + g ((t, r'), β)) s r =
         (fun α => cechDiff4 (fun t r' β => f ((t, r'), β)) s r α + cechDiff4 (fun t r' β => g ((t, r'), β)) s r α) :=
       funext (cechDiff4_add _ _ s r)
     have h0 : (fun (_ : Exp6) => (0 : k) + 0) = fun _ => 0 := funext (fun _ => add_zero 0)
     dsimp only; rw [heq]; rw [h0] at h; exact h⟩,
   fun a f hf => ⟨fun s r => isOP5_smul a (hf.1 s r), fun s r => by
     have h := isOGRel_smul a (hf.2 s r)
     have heq : cechDiff4 (fun t r' β => a * f ((t, r'), β)) s r =
         (fun α => a * cechDiff4 (fun t r' β => f ((t, r'), β)) s r α) :=
       funext (cechDiff4_smul a _ s r)
     have h0 : (fun (_ : Exp6) => a * (0 : k)) = fun _ => 0 := funext (fun _ => mul_zero a)
     dsimp only; rw [heq]; rw [h0] at h; exact h⟩⟩

private lemma isSubspace_IsOG4Coboundary {k : Type} [Field k] (d : Int) :
    ∀ (q : Nat), IsSubspace k (fun f : (Simplex q × Fin 4) × Exp6 → k => IsOG4Coboundary k d q (fun s r α => f ((s, r), α)))
  | 0 =>
    ⟨fun s _ => isOGRel_refl d s _,
     fun _ _ hf hg s r => by
       have h := isOGRel_add (hf s r) (hg s r)
       have h0 : (fun (_ : Exp6) => (0 : k) + 0) = fun _ => 0 := funext (fun _ => add_zero 0)
       rw [h0] at h; exact h,
     fun a _ hf s r => by
       have h := isOGRel_smul a (hf s r)
       have h0 : (fun (_ : Exp6) => a * (0 : k)) = fun _ => 0 := funext (fun _ => mul_zero a)
       rw [h0] at h; exact h⟩
  | _ + 1 =>
    ⟨⟨fun _ _ _ => 0, fun s _ => isOP5_zero d s, fun s r => by rw [cechDiff4_zero]; exact isOGRel_refl d s _⟩,
     fun _ _ ⟨b₁, hb₁, hcb₁⟩ ⟨b₂, hb₂, hcb₂⟩ =>
       ⟨fun s r α => b₁ s r α + b₂ s r α, fun s r => isOP5_add (hb₁ s r) (hb₂ s r), fun s r => by
         have h := isOGRel_add (hcb₁ s r) (hcb₂ s r)
         have heq : cechDiff4 (fun t r' β => b₁ t r' β + b₂ t r' β) s r =
             fun α => cechDiff4 b₁ s r α + cechDiff4 b₂ s r α := funext (cechDiff4_add b₁ b₂ s r)
         rw [heq]; exact h⟩,
     fun a _ ⟨b, hb, hcb⟩ =>
       ⟨fun s r α => a * b s r α, fun s r => isOP5_smul a (hb s r), fun s r => by
         have h := isOGRel_smul a (hcb s r)
         have heq : cechDiff4 (fun t r' β => a * b t r' β) s r =
             fun α => a * cechDiff4 b s r α := funext (cechDiff4_smul a b s r)
         rw [heq]; exact h⟩⟩

private lemma finSum_mul_split {k : Type} [Field k] :
    ∀ (m n : Nat) (f : Fin (m * n) → k),
      finSum f = finSum (fun r : Fin m => finSum (fun t : Fin n =>
        f ⟨r.val * n + t.val, by
          have hr := r.isLt; have ht := t.isLt
          have h1 : (r.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hr
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩))
  | 0, n, f => by
    have h0 : 0 * n = 0 := Nat.zero_mul n
    rw [finSum_cast h0]; rfl
  | m + 1, n, f => by
    have hsplit : (m + 1) * n = n + m * n := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [finSum_cast hsplit, finSum_split, finSum]
    congr 1
    · exact finSum_congr (fun t => by congr 1; exact Fin.ext (by simp))
    · rw [finSum_mul_split m n (fun i => f ⟨n + i.val, by omega⟩)]
      refine finSum_congr (fun r => finSum_congr (fun t => ?_))
      congr 1; apply Fin.ext; dsimp
      rw [Nat.add_mul, Nat.one_mul]; omega

private theorem cohom_OG4 {k : Type} [Field k] [DecidableEq k] (i : Nat) (d : Int) :
    HasCohomDim4 k (IsOG4Cocycle k d i) (IsOG4Coboundary k d i) (4 * dimO i d) := by
  obtain ⟨e, heZ, heInd, heSpan⟩ := cohom_OG (k := k) i d
  let n := dimO i d
  by_cases hn : n = 0
  · have h4n : 4 * n = 0 := by omega
    rw [show 4 * dimO i d = 0 from h4n]
    refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun _ _ j => Fin.elim0 j, fun z hz => ?_⟩
    refine ⟨fun j => Fin.elim0 j, ?_⟩
    have hcomp : ∀ r : Fin 4, IsOGCoboundary k d i (fun s α => z s r α) := by
      intro r
      obtain ⟨a, ha⟩ := heSpan (fun s α => z s r α) ⟨fun s => hz.1 s r, fun s => hz.2 s r⟩
      have h0 : (fun s α => z s r α - finSum (fun j => a j * e j s α)) = (fun s α => z s r α) := by
        funext s α
        have hfs : finSum (fun j : Fin (dimO i d) => a j * e j s α) = 0 := by
          rw [finSum_cast (show dimO i d = 0 from hn)]; rfl
        rw [hfs, sub_zero_k]
      rwa [h0] at ha
    cases i with
    | zero =>
      intro s r
      have h0 := hcomp r s
      simpa only [finSum, sub_zero_k] using h0
    | succ q =>
      obtain ⟨bArr, hbArr⟩ := fin_exists_choice (fun r : Fin 4 => hcomp r)
      refine ⟨fun s r α => bArr r s α, fun s r => (hbArr r).1 s, fun s r => ?_⟩
      have hcd : cechDiff4 (fun s r α => bArr r s α) s r = cechDiff1 (bArr r) s := rfl
      rw [hcd]; have h0 := (hbArr r).2 s; simpa only [finSum, sub_zero_k] using h0
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let E : Fin (4 * n) → Simplex i → Fin 4 → Exp6 → k := fun j s r α =>
      if r.val = j.val / n then e ⟨j.val % n, Nat.mod_lt _ hn_pos⟩ s α else 0
    refine ⟨E, ?_, ?_, ?_⟩
    · intro j
      refine ⟨fun s r => ?_, fun s r => ?_⟩
      · dsimp only [E]
        by_cases hr : r.val = j.val / n
        · simp only [hr, ↓reduceIte]; exact (heZ _).1 s
        · simp only [hr, ↓reduceIte]; exact isOP5_zero d s
      · by_cases hr : r.val = j.val / n
        · have heq : cechDiff4 (E j) s r = cechDiff1 (e ⟨j.val % n, Nat.mod_lt _ hn_pos⟩) s := by
            funext α; simp only [cechDiff4, cechDiff1, E, hr, ↓reduceIte]
          rw [heq]; exact (heZ _).2 s
        · have heq : cechDiff4 (E j) s r = fun _ => 0 := by
            funext α; simp only [cechDiff4, E, hr, ↓reduceIte, altSum_eq_finSum_signPow]
            exact (finSum_congr (fun _ => mul_zero _)).trans (finSum_zero _)
          rw [heq]; exact isOGRel_refl d s _
    · intro a ha j
      let r0 : Fin 4 := ⟨j.val / n, by have := j.isLt; exact Nat.div_lt_of_lt_mul (by omega)⟩
      let t0 : Fin n := ⟨j.val % n, Nat.mod_lt _ hn_pos⟩
      have hcomb_eq : ∀ s α,
          finSum (fun idx : Fin (4 * n) => a idx * E idx s r0 α) =
          finSum (fun t : Fin n => a ⟨r0.val * n + t.val, by
            have hr := r0.isLt; have ht := t.isLt
            have h1 : (r0.val + 1) * n ≤ 4 * n := Nat.mul_le_mul_right n hr
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ * e t s α) := by
        intro s α
        rw [finSum_mul_split 4 n (fun idx => a idx * E idx s r0 α)]
        rw [finSum_single r0]
        · refine finSum_congr (fun t => ?_)
          have hdiv : (r0.val * n + t.val) / n = r0.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
          have hmod : (r0.val * n + t.val) % n = t.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
          simp only [E, hdiv, ↓reduceIte]
          congr 2; exact Fin.ext hmod
        · intro r' hne
          refine (finSum_congr (fun t => ?_)).trans (finSum_zero _)
          have hdiv : (r'.val * n + t.val) / n = r'.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
          have hne_val : r0.val ≠ r'.val := fun h => hne (Fin.ext h.symm)
          simp only [E, hdiv, hne_val, ↓reduceIte, mul_zero]
      have hcob_r0 : IsOGCoboundary k d i (fun s α => finSum (fun t : Fin n =>
          a ⟨r0.val * n + t.val, by
            have hr := r0.isLt; have ht := t.isLt
            have h1 : (r0.val + 1) * n ≤ 4 * n := Nat.mul_le_mul_right n hr
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ * e t s α)) := by
        cases i with
        | zero =>
          intro s
          have h := ha s r0
          have heq : (fun α => finSum (fun idx => a idx * E idx s r0 α)) =
              (fun α => finSum (fun t : Fin n => a ⟨r0.val * n + t.val, by
                have hr := r0.isLt; have ht := t.isLt
                have h1 : (r0.val + 1) * n ≤ 4 * n := Nat.mul_le_mul_right n hr
                rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ * e t s α)) := funext (hcomb_eq s)
          dsimp only at h; rwa [heq] at h
        | succ q =>
          obtain ⟨b, hbOP, hcb⟩ := ha
          refine ⟨fun s α => b s r0 α, fun s => hbOP s r0, fun s => ?_⟩
          have h := hcb s r0
          have heq : (fun α => finSum (fun idx => a idx * E idx s r0 α)) =
              (fun α => finSum (fun t : Fin n => a ⟨r0.val * n + t.val, by
                have hr := r0.isLt; have ht := t.isLt
                have h1 : (r0.val + 1) * n ≤ 4 * n := Nat.mul_le_mul_right n hr
                rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ * e t s α)) := funext (hcomb_eq s)
          dsimp only at h; rwa [heq] at h
      have hzero := heInd _ hcob_r0 t0
      have hj_eq : (⟨r0.val * n + t0.val, by
        have hr := r0.isLt; have ht := t0.isLt
        have h1 : (r0.val + 1) * n ≤ 4 * n := Nat.mul_le_mul_right n hr
        rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ : Fin (4 * n)) = j := by
        apply Fin.ext; dsimp only [r0, t0]
        have := Nat.div_add_mod j.val n; rw [Nat.mul_comm]; exact this
      rwa [hj_eq] at hzero
    · intro z hz
      have hcomp : ∀ r : Fin 4, ∃ a : Fin n → k,
          IsOGCoboundary k d i (fun s α => z s r α - finSum (fun t => a t * e t s α)) :=
        fun r => heSpan (fun s α => z s r α) ⟨fun s => hz.1 s r, fun s => hz.2 s r⟩
      obtain ⟨aArr, haArr⟩ := fin_exists_choice hcomp
      let a : Fin (4 * n) → k := fun j =>
        aArr ⟨j.val / n, by have := j.isLt; exact Nat.div_lt_of_lt_mul (by omega)⟩
             ⟨j.val % n, Nat.mod_lt _ hn_pos⟩
      refine ⟨a, ?_⟩
      have hcomb_eq : ∀ s r α,
          finSum (fun idx : Fin (4 * n) => a idx * E idx s r α) =
          finSum (fun t : Fin n => aArr r t * e t s α) := by
        intro s r α
        rw [finSum_mul_split 4 n (fun idx => a idx * E idx s r α)]
        rw [finSum_single r]
        · refine finSum_congr (fun t => ?_)
          have hdiv : (r.val * n + t.val) / n = r.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
          have hmod : (r.val * n + t.val) % n = t.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
          simp only [E, a, hdiv, ↓reduceIte]
          have ht_eq : (⟨(r.val * n + t.val) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = t := Fin.ext hmod
          rw [ht_eq]
        · intro r' hne
          refine (finSum_congr (fun t => ?_)).trans (finSum_zero _)
          have hdiv : (r'.val * n + t.val) / n = r'.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
          have hne_val : r.val ≠ r'.val := fun h => hne (Fin.ext h.symm)
          simp only [E, hdiv, hne_val, ↓reduceIte, mul_zero]
      cases i with
      | zero =>
        intro s r
        have heq : (fun α => z s r α - finSum (fun idx => a idx * E idx s r α)) =
            (fun α => z s r α - finSum (fun t => aArr r t * e t s α)) :=
          funext (fun α => by rw [hcomb_eq s r α])
        dsimp only; rw [heq]; exact haArr r s
      | succ q =>
        obtain ⟨bArr, hbArr⟩ := fin_exists_choice (fun r : Fin 4 => haArr r)
        refine ⟨fun s r α => bArr r s α, fun s r => (hbArr r).1 s, fun s r => ?_⟩
        have heq : (fun α => z s r α - finSum (fun idx => a idx * E idx s r α)) =
            (fun α => z s r α - finSum (fun t => aArr r t * e t s α)) :=
          funext (fun α => by rw [hcomb_eq s r α])
        dsimp only; rw [heq]; exact (hbArr r).2 s

/-! ### Unified Plücker Bundle `pl b d`: `pl true d = 𝒮(d)`, `pl false d = 𝒬(d - 1)` -/

private def plMat {k : Type} [Field k] (b : Bool) (v : Fin 4 → Exp6 → k) : Fin 4 → Exp6 → k :=
  if b then matM v else matMtilde v

private def plSec (k : Type) [Field k] (b : Bool) (d : Int) {q : Nat} (s : Simplex q)
    (v : Fin 4 → Exp6 → k) : Prop :=
  (∀ r : Fin 4, IsOP5 k d s (v r)) ∧
  (∀ r : Fin 4, IsOGRel k (d + 1) s (plMat b v r) (fun _ => 0))

private def plCocycle (k : Type) [Field k] (b : Bool) (d : Int) (q : Nat)
    (c : Simplex q → Fin 4 → Exp6 → k) : Prop :=
  (∀ s : Simplex q, plSec k b d s (c s)) ∧
  (∀ s : Simplex (q + 1), ∀ r : Fin 4, IsOGRel k d s (cechDiff4 c s r) (fun _ => 0))

private def plCoboundary (k : Type) [Field k] (b : Bool) (d : Int) :
    ∀ (q : Nat), (Simplex q → Fin 4 → Exp6 → k) → Prop
  | 0, c => ∀ s : Simplex 0, ∀ r : Fin 4, IsOGRel k d s (c s r) (fun _ => 0)
  | q + 1, c =>
    ∃ u : Simplex q → Fin 4 → Exp6 → k,
      (∀ s : Simplex q, plSec k b d s (u s)) ∧
      (∀ s : Simplex (q + 1), ∀ r : Fin 4, IsOGRel k d s (c s r) (cechDiff4 u s r))

private lemma plMat_add {k : Type} [Field k] (b : Bool) (u v : Fin 4 → Exp6 → k) (r : Fin 4) (α : Exp6) :
    plMat b (fun i β => u i β + v i β) r α = plMat b u r α + plMat b v r α := by
  cases b <;> simp only [plMat, Bool.false_eq_true, ↓reduceIte]
  · exact matMtilde_add u v r α
  · exact matM_add u v r α

private lemma plMat_sub {k : Type} [Field k] (b : Bool) (u v : Fin 4 → Exp6 → k) (r : Fin 4) (α : Exp6) :
    plMat b (fun i β => u i β - v i β) r α = plMat b u r α - plMat b v r α := by
  cases b <;> simp only [plMat, Bool.false_eq_true, ↓reduceIte]
  · exact matMtilde_sub u v r α
  · exact matM_sub u v r α

private lemma plMat_smul {k : Type} [Field k] (b : Bool) (a : k) (v : Fin 4 → Exp6 → k) (r : Fin 4) (α : Exp6) :
    plMat b (fun i β => a * v i β) r α = a * plMat b v r α := by
  cases b <;> simp only [plMat, Bool.false_eq_true, ↓reduceIte]
  · exact matMtilde_smul a v r α
  · exact matM_smul a v r α

private lemma plMat_zero {k : Type} [Field k] (b : Bool) (r : Fin 4) (α : Exp6) :
    plMat b (fun _ _ => (0 : k)) r α = 0 := by
  have h := plMat_smul b (0 : k) (fun _ _ => (0 : k)) r α
  have heq : (fun (_ : Fin 4) (_ : Exp6) => (0 : k) * 0) = fun _ _ => 0 :=
    funext (fun _ => funext (fun _ => zero_mul 0))
  rw [heq, zero_mul] at h; exact h

private lemma plMat_isOP5 {k : Type} [Field k] (b : Bool) {d : Int} {q : Nat} {s : Simplex q}
    {v : Fin 4 → Exp6 → k} (hv : ∀ r, IsOP5 k d s (v r)) (r : Fin 4) :
    IsOP5 k (d + 1) s (plMat b v r) := by
  cases b <;> simp only [plMat, Bool.false_eq_true, ↓reduceIte]
  · exact isOP5_matMtilde hv r
  · exact isOP5_matM hv r

private lemma plMat_isOGRel {k : Type} [Field k] (b : Bool) {d : Int} {q : Nat} {s : Simplex q}
    {u v : Fin 4 → Exp6 → k} (h : ∀ r, IsOGRel k d s (u r) (v r)) (r : Fin 4) :
    IsOGRel k (d + 1) s (plMat b u r) (plMat b v r) := by
  cases b <;> simp only [plMat, Bool.false_eq_true, ↓reduceIte]
  · exact isOGRel_matMtilde h r
  · exact isOGRel_matM h r

private lemma plMat_comp_zero {k : Type} [Field k] (b : Bool) {d : Int} {q : Nat} {s : Simplex q}
    {v : Fin 4 → Exp6 → k} (hv : ∀ r, IsOP5 k d s (v r)) (r : Fin 4) :
    IsOGRel k (d + 1 + 1) s (plMat (!b) (plMat b v) r) (fun _ => 0) := by
  have hneg : IsOP5 k ((d + 1 + 1) - 2) s (fun α => -(v r α)) := by
    rw [show (d + 1 + 1) - 2 = d by omega]; exact isOP5_neg (hv r)
  cases b <;> simp only [plMat, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨fun α => -(v r α), hneg, fun α => by
      rw [sub_zero_k, mulQ_neg]; exact matM_matMtilde v r α⟩
  · exact ⟨fun α => -(v r α), hneg, fun α => by
      rw [sub_zero_k, mulQ_neg]; exact matMtilde_matM v r α⟩

private lemma plMat_cechDiff4 {k : Type} [Field k] (b : Bool) {q : Nat}
    (c : Simplex q → Fin 4 → Exp6 → k) (s : Simplex (q + 1)) (r : Fin 4) (α : Exp6) :
    plMat b (cechDiff4 c s) r α = cechDiff4 (fun t => plMat b (c t)) s r α := by
  have hlin : ∀ {m : Nat} (f : Fin m → Fin 4 → Exp6 → k),
      plMat b (fun r' β => altSum (fun j => f j r' β)) r α =
      altSum (fun j => plMat b (f j) r α) := by
    intro m
    induction m with
    | zero => intro _; simp only [altSum]; exact plMat_zero b r α
    | succ m ih =>
      intro f; simp only [altSum]
      rw [plMat_sub, ih (fun j => f j.succ)]
  exact hlin (fun j => c (s.face j))

private lemma plExact {k : Type} [Field k] (b : Bool) (d : Int) {q : Nat} (s : Simplex q)
    {w : Fin 4 → Exp6 → k} (hw : ∀ r, IsOP5 k (d + 1) s (w r))
    (hker : ∀ r, IsOGRel k (d + 2) s (plMat (!b) w r) (fun _ => 0)) :
    ∃ v : Fin 4 → Exp6 → k, (∀ r, IsOP5 k d s (v r)) ∧
      ∀ r, IsOGRel k (d + 1) s (plMat b v r) (w r) := by
  cases b
  · simp only [plMat, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hker ⊢
    exact exact_Mtilde_M d s hw hker
  · simp only [plMat, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hker ⊢
    exact exact_M_Mtilde d s hw hker

private lemma plSec_zero {k : Type} [Field k] (b : Bool) (d : Int) {q : Nat} (s : Simplex q) :
    plSec k b d s (fun _ _ => 0) :=
  ⟨fun _ => isOP5_zero d s, fun r => by
    have h0 : plMat b (fun _ _ => (0 : k)) r = fun _ => 0 := funext (plMat_zero b r)
    rw [h0]; exact isOGRel_refl (d + 1) s _⟩

private lemma plSec_add {k : Type} [Field k] {b : Bool} {d : Int} {q : Nat} {s : Simplex q}
    {u v : Fin 4 → Exp6 → k} (hu : plSec k b d s u) (hv : plSec k b d s v) :
    plSec k b d s (fun r α => u r α + v r α) :=
  ⟨fun r => isOP5_add (hu.1 r) (hv.1 r), fun r => by
    have h := isOGRel_add (hu.2 r) (hv.2 r)
    have heq : plMat b (fun r' α => u r' α + v r' α) r = fun α => plMat b u r α + plMat b v r α :=
      funext (plMat_add b u v r)
    have h0 : (fun (_ : Exp6) => (0 : k) + 0) = fun _ => 0 := funext (fun _ => add_zero 0)
    rw [heq]; rw [h0] at h; exact h⟩

private lemma plSec_smul {k : Type} [Field k] {b : Bool} {d : Int} {q : Nat} {s : Simplex q}
    (a : k) {v : Fin 4 → Exp6 → k} (hv : plSec k b d s v) :
    plSec k b d s (fun r α => a * v r α) :=
  ⟨fun r => isOP5_smul a (hv.1 r), fun r => by
    have h := isOGRel_smul a (hv.2 r)
    have heq : plMat b (fun r' α => a * v r' α) r = fun α => a * plMat b v r α :=
      funext (plMat_smul b a v r)
    have h0 : (fun (_ : Exp6) => a * (0 : k)) = fun _ => 0 := funext (fun _ => mul_zero a)
    rw [heq]; rw [h0] at h; exact h⟩

private lemma isSubspace_plCocycle {k : Type} [Field k] (b : Bool) (d : Int) (q : Nat) :
    IsSubspace k (fun f : (Simplex q × Fin 4) × Exp6 → k => plCocycle k b d q (fun s r α => f ((s, r), α))) :=
  ⟨⟨fun s => plSec_zero b d s, fun s r => by rw [cechDiff4_zero]; exact isOGRel_refl d s _⟩,
   fun f g hf hg => ⟨fun s => plSec_add (hf.1 s) (hg.1 s), fun s r => by
     have h := isOGRel_add (hf.2 s r) (hg.2 s r)
     have heq : cechDiff4 (fun t r' β => f ((t, r'), β) + g ((t, r'), β)) s r =
         fun α => cechDiff4 (fun t r' β => f ((t, r'), β)) s r α + cechDiff4 (fun t r' β => g ((t, r'), β)) s r α :=
       funext (cechDiff4_add _ _ s r)
     have h0 : (fun (_ : Exp6) => (0 : k) + 0) = fun _ => 0 := funext (fun _ => add_zero 0)
     dsimp only; rw [heq]; rw [h0] at h; exact h⟩,
   fun a f hf => ⟨fun s => plSec_smul a (hf.1 s), fun s r => by
     have h := isOGRel_smul a (hf.2 s r)
     have heq : cechDiff4 (fun t r' β => a * f ((t, r'), β)) s r =
         fun α => a * cechDiff4 (fun t r' β => f ((t, r'), β)) s r α :=
       funext (cechDiff4_smul a _ s r)
     have h0 : (fun (_ : Exp6) => a * (0 : k)) = fun _ => 0 := funext (fun _ => mul_zero a)
     dsimp only; rw [heq]; rw [h0] at h; exact h⟩⟩

private lemma isSubspace_plCoboundary {k : Type} [Field k] (b : Bool) (d : Int) :
    ∀ (q : Nat), IsSubspace k (fun f : (Simplex q × Fin 4) × Exp6 → k => plCoboundary k b d q (fun s r α => f ((s, r), α)))
  | 0 =>
    ⟨fun s _ => isOGRel_refl d s _,
     fun _ _ hf hg s r => by
       have h := isOGRel_add (hf s r) (hg s r)
       have h0 : (fun (_ : Exp6) => (0 : k) + 0) = fun _ => 0 := funext (fun _ => add_zero 0)
       rw [h0] at h; exact h,
     fun a _ hf s r => by
       have h := isOGRel_smul a (hf s r)
       have h0 : (fun (_ : Exp6) => a * (0 : k)) = fun _ => 0 := funext (fun _ => mul_zero a)
       rw [h0] at h; exact h⟩
  | _ + 1 =>
    ⟨⟨fun _ _ _ => 0, fun s => plSec_zero b d s, fun s r => by rw [cechDiff4_zero]; exact isOGRel_refl d s _⟩,
     fun _ _ ⟨u₁, hu₁, hcb₁⟩ ⟨u₂, hu₂, hcb₂⟩ =>
       ⟨fun s r α => u₁ s r α + u₂ s r α, fun s => plSec_add (hu₁ s) (hu₂ s), fun s r => by
         have h := isOGRel_add (hcb₁ s r) (hcb₂ s r)
         have heq : cechDiff4 (fun t r' β => u₁ t r' β + u₂ t r' β) s r =
             fun α => cechDiff4 u₁ s r α + cechDiff4 u₂ s r α := funext (cechDiff4_add u₁ u₂ s r)
         rw [heq]; exact h⟩,
     fun a _ ⟨u, hu, hcb⟩ =>
       ⟨fun s r α => a * u s r α, fun s => plSec_smul a (hu s), fun s r => by
         have h := isOGRel_smul a (hcb s r)
         have heq : cechDiff4 (fun t r' β => a * u t r' β) s r =
             fun α => a * cechDiff4 u s r α := funext (cechDiff4_smul a u s r)
         rw [heq]; exact h⟩⟩

/-- Constructive lifting of any `q`-cochain `w` of `pl (!b) (d + 1)` to a `q`-cochain `v`
    of `𝒪_G(d)⁴` with `plMat b (v s) ≡ w s` on every `q`-simplex `s`. -/
private lemma pl_lift_cochain {k : Type} [Field k] (b : Bool) (d : Int) (q : Nat)
    (w : Simplex q → Fin 4 → Exp6 → k) (hw : ∀ s, plSec k (!b) (d + 1) s (w s)) :
    ∃ v : Simplex q → Fin 4 → Exp6 → k,
      (∀ s r, IsOP5 k d s (v s r)) ∧
      (∀ s r, IsOGRel k (d + 1) s (plMat b (v s) r) (w s r)) := by
  have hencode_lt : ∀ {m : Nat} (f : Fin m → Fin 6), encodeSimplex f < 6 ^ m := by
    intro m; induction m with
    | zero => intro _; simp only [encodeSimplex]; decide
    | succ m ih =>
      intro f; simp only [encodeSimplex, Nat.pow_succ]
      have h0 := (f 0).isLt; have hr := ih (fun i => f i.succ); omega
  have hdec_enc : ∀ {m : Nat} (f : Fin m → Fin 6), decodeSimplex m (encodeSimplex f) = f := by
    intro m; induction m with
    | zero => intro f; funext i; exact Fin.elim0 i
    | succ m ih =>
      intro f; funext i
      by_cases hi : i.val = 0
      · simp only [decodeSimplex, encodeSimplex, hi, ↓reduceDIte]
        apply Fin.ext; dsimp
        have h0 := (f 0).isLt
        rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
        exact congrArg Fin.val (congrArg f (Fin.ext hi.symm))
      · simp only [decodeSimplex, encodeSimplex, hi, ↓reduceDIte]
        have h0 := (f 0).isLt
        have hdiv : ((f 0).val + 6 * encodeSimplex (fun j => f j.succ)) / 6 =
            encodeSimplex (fun j => f j.succ) := by
          rw [Nat.add_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt h0, Nat.add_zero]
        rw [hdiv, ih]
        exact congrArg f (Fin.ext (by dsimp; omega))
  have hex_code : ∀ code : Fin (6 ^ (q + 1)), ∃ v : Fin 4 → Exp6 → k,
      ∀ s : Simplex q, encodeSimplex s.verts = code.val →
        (∀ r, IsOP5 k d s (v r)) ∧ (∀ r, IsOGRel k (d + 1) s (plMat b v r) (w s r)) := by
    intro code
    by_cases hm : ∀ a c : Fin (q + 1), a.val < c.val →
        (decodeSimplex (q + 1) code.val a).val < (decodeSimplex (q + 1) code.val c).val
    · let s₀ : Simplex q := ⟨decodeSimplex (q + 1) code.val, hm⟩
      obtain ⟨v, hvOP, hvm⟩ := plExact b d s₀ (hw s₀).1 (fun r => by simpa only [show d + 1 + 1 = d + 2 by omega] using (hw s₀).2 r)
      refine ⟨v, fun s hs => ?_⟩
      have heq : s = s₀ := simplex_ext (by
        change s.verts = decodeSimplex (q + 1) code.val; rw [← hs, hdec_enc])
      rw [heq]; exact ⟨hvOP, hvm⟩
    · refine ⟨fun _ _ => 0, fun s hs => ?_⟩
      exfalso; apply hm; intro a c hac
      have hdeq : decodeSimplex (q + 1) code.val = s.verts := by rw [← hs, hdec_enc]
      rw [hdeq]; exact s.strictMono a c hac
  obtain ⟨vArr, hvArr⟩ := fin_exists_choice hex_code
  refine ⟨fun s => vArr ⟨encodeSimplex s.verts, hencode_lt s.verts⟩,
    fun s r => (hvArr ⟨encodeSimplex s.verts, hencode_lt s.verts⟩ s rfl).1 r,
    fun s r => (hvArr ⟨encodeSimplex s.verts, hencode_lt s.verts⟩ s rfl).2 r⟩

private lemma og4_zero_of_dimO_zero {k : Type} [Field k] [DecidableEq k]
    (i : Nat) (d : Int) (hdim : dimO i d = 0)
    (c : Simplex i → Fin 4 → Exp6 → k) (hc : IsOG4Cocycle k d i c) :
    IsOG4Coboundary k d i c := by
  have h := cohom_OG4 (k := k) i d
  rw [hdim, Nat.mul_zero, hasCohomDim4_iff_hasDim, hasDim_zero_iff] at h
  exact h (fun p => c p.1.1 p.1.2 p.2) hc

/-- Universal LES Lemma 1: `H^q(pl b d) = 0` for all `q ≥ 5` and all `b, d`. -/
private lemma les_vanish_ge5 {k : Type} [Field k] [DecidableEq k]
    (b : Bool) (d : Int) (q : Nat) (hq : 5 ≤ q) :
    HasCohomDim4 k (plCocycle k b d q) (plCoboundary k b d q) 0 := by
  rw [hasCohomDim4_iff_hasDim, hasDim_zero_iff]
  intro w hw
  cases q with
  | zero => omega
  | succ q' =>
    by_cases hq5 : q' = 4
    · subst hq5
      have hw' : ∀ s : Simplex 5, plSec k (!(!b)) ((d - 1) + 1) s (fun r α => w ((s, r), α)) := by
        intro s; simp only [Bool.not_not, show (d - 1) + 1 = d by omega]; exact hw.1 s
      obtain ⟨v, hvOP, hvm⟩ := pl_lift_cochain (!b) (d - 1) 5 (fun s r α => w ((s, r), α)) hw'
      have hv_coc : IsOG4Cocycle k (d - 1) 5 v :=
        ⟨hvOP, fun s _ => False.elim (simplex_ge_six_empty (q := 6) (by omega) s)⟩
      have hdim0 : dimO 5 (d - 1) = 0 := by simp [dimO]
      obtain ⟨u, huOP, hcu⟩ := og4_zero_of_dimO_zero 5 (d - 1) hdim0 v hv_coc
      refine ⟨fun s => plMat (!b) (u s), fun s => ?_, fun s r => ?_⟩
      · refine ⟨fun r => ?_, fun r => ?_⟩
        · have h1 := plMat_isOP5 (!b) (huOP s) r
          rwa [show (d - 1) + 1 = d by omega] at h1
        · have h1 := plMat_comp_zero (!b) (huOP s) r
          simp only [Bool.not_not, show (d - 1) + 1 + 1 = d + 1 by omega] at h1
          exact h1
      · have h1 : IsOGRel k d s (fun α => w ((s, r), α)) (plMat (!b) (v s) r) := by
          have h := isOGRel_symm (hvm s r)
          rwa [show (d - 1) + 1 = d by omega] at h
        have h2 : IsOGRel k d s (plMat (!b) (v s) r) (plMat (!b) (cechDiff4 u s) r) := by
          have h := plMat_isOGRel (!b) (hcu s) r
          rwa [show (d - 1) + 1 = d by omega] at h
        have h3 : plMat (!b) (cechDiff4 u s) r = cechDiff4 (fun t => plMat (!b) (u t)) s r :=
          funext (plMat_cechDiff4 (!b) u s r)
        rw [← h3]; exact isOGRel_trans h1 h2
    · refine ⟨fun _ _ _ => 0, fun s => plSec_zero b d s,
        fun s _ => False.elim (simplex_ge_six_empty (q := q' + 1) (by omega) s)⟩

/-- Universal LES Lemma 2: Connecting isomorphism `H^{q+1}(pl b d) ≅ H^q(pl (!b) (d+1))`
    whenever `H^q(𝒪_G(d)⁴) = 0` and `H^{q+1}(𝒪_G(d)⁴) = 0`. -/
private lemma les_connecting_iso {k : Type} [Field k] [DecidableEq k]
    (b : Bool) (d : Int) (q : Nat)
    (hO0 : dimO q d = 0) (hO1 : dimO (q + 1) d = 0) (n : Nat) :
    HasCohomDim4 k (plCocycle k b d (q + 1)) (plCoboundary k b d (q + 1)) n ↔
    HasCohomDim4 k (plCocycle k (!b) (d + 1) q) (plCoboundary k (!b) (d + 1) q) n := by
  let ι1 := (Simplex q × Fin 4) × Exp6
  let ι2 := (Simplex (q + 1) × Fin 4) × Exp6
  let ιL := ι1 ⊕ ι2
  let Z_lift : (ιL → k) → Prop := fun vu =>
    (∀ s r, IsOP5 k d s (fun α => vu (Sum.inl ((s, r), α)))) ∧
    plCocycle k b d (q + 1) (fun s r α => vu (Sum.inr ((s, r), α))) ∧
    (∀ s r, IsOGRel k d s (cechDiff4 (fun t r' β => vu (Sum.inl ((t, r'), β))) s r)
                          (fun α => vu (Sum.inr ((s, r), α))))
  let B_lift : (ιL → k) → Prop := fun vu =>
    Z_lift vu ∧ plCoboundary k b d (q + 1) (fun s r α => vu (Sum.inr ((s, r), α)))
  have hZ_lift : IsSubspace k Z_lift :=
    ⟨⟨fun s _ => isOP5_zero d s, (isSubspace_plCocycle b d (q + 1)).1,
      fun s r => by rw [cechDiff4_zero]; exact isOGRel_refl d s _⟩,
     fun f g hf hg => ⟨fun s r => isOP5_add (hf.1 s r) (hg.1 s r),
       (isSubspace_plCocycle b d (q + 1)).2.1 (fun p => f (Sum.inr p)) (fun p => g (Sum.inr p)) hf.2.1 hg.2.1,
       fun s r => by
         have h := isOGRel_add (hf.2.2 s r) (hg.2.2 s r)
         have heq : cechDiff4 (fun t r' β => f (Sum.inl ((t, r'), β)) + g (Sum.inl ((t, r'), β))) s r =
             fun α => cechDiff4 (fun t r' β => f (Sum.inl ((t, r'), β))) s r α +
                      cechDiff4 (fun t r' β => g (Sum.inl ((t, r'), β))) s r α :=
           funext (cechDiff4_add _ _ s r)
         rw [heq]; exact h⟩,
     fun a f hf => ⟨fun s r => isOP5_smul a (hf.1 s r),
       (isSubspace_plCocycle b d (q + 1)).2.2 a (fun p => f (Sum.inr p)) hf.2.1,
       fun s r => by
         have h := isOGRel_smul a (hf.2.2 s r)
         have heq : cechDiff4 (fun t r' β => a * f (Sum.inl ((t, r'), β))) s r =
             fun α => a * cechDiff4 (fun t r' β => f (Sum.inl ((t, r'), β))) s r α :=
           funext (cechDiff4_smul a _ s r)
         rw [heq]; exact h⟩⟩
  let pi2 : LinMap k Z_lift B_lift
      (fun u : ι2 → k => plCocycle k b d (q + 1) (fun s r α => u ((s, r), α)))
      (fun u : ι2 → k => plCoboundary k b d (q + 1) (fun s r α => u ((s, r), α))) :=
    { fn := fun vu p => vu (Sum.inr p)
      map_add := fun _ _ _ => rfl
      map_smul := fun _ _ _ => rfl
      map_Z := fun _ h => h.2.1
      map_B := fun _ h => h.2 }
  let pi1 : LinMap k Z_lift B_lift
      (fun w : ι1 → k => plCocycle k (!b) (d + 1) q (fun s r α => w ((s, r), α)))
      (fun w : ι1 → k => plCoboundary k (!b) (d + 1) q (fun s r α => w ((s, r), α))) :=
    { fn := fun vu p => plMat b (fun r α => vu (Sum.inl ((p.1.1, r), α))) p.1.2 p.2
      map_add := fun _ _ ⟨⟨_, r⟩, α⟩ => plMat_add b _ _ r α
      map_smul := fun a _ ⟨⟨_, r⟩, α⟩ => plMat_smul b a _ r α
      map_Z := fun vu hvu =>
        ⟨fun s => ⟨fun r => plMat_isOP5 b (hvu.1 s) r,
                   fun r => plMat_comp_zero b (hvu.1 s) r⟩,
         fun s r => by
           have h1 : cechDiff4 (fun t => plMat b (fun r' β => vu (Sum.inl ((t, r'), β)))) s r =
               plMat b (cechDiff4 (fun t r' β => vu (Sum.inl ((t, r'), β))) s) r :=
             (funext (plMat_cechDiff4 b _ s r)).symm
           rw [h1]
           exact isOGRel_trans (plMat_isOGRel b (hvu.2.2 s) r) ((hvu.2.1.1 s).2 r)⟩
      map_B := fun vu ⟨hvuZ, ⟨u, huSec, hcu⟩⟩ => by
        have hdiff_coc : IsOG4Cocycle k d q (fun s r α => vu (Sum.inl ((s, r), α)) - u s r α) :=
          ⟨fun s r => isOP5_sub (hvuZ.1 s r) ((huSec s).1 r), fun s r => by
            have heq : cechDiff4 (fun t r' β => vu (Sum.inl ((t, r'), β)) - u t r' β) s r =
                fun α => cechDiff4 (fun t r' β => vu (Sum.inl ((t, r'), β))) s r α - cechDiff4 u s r α :=
              funext (cechDiff4_sub _ _ s r)
            rw [heq]
            have hrel := isOGRel_trans (hvuZ.2.2 s r) (hcu s r)
            obtain ⟨h, hh, he⟩ := hrel
            exact ⟨h, hh, fun α => by rw [sub_zero_k]; exact he α⟩⟩
        have hcob := og4_zero_of_dimO_zero q d hO0 _ hdiff_coc
        cases q with
        | zero =>
          intro s r
          have h1 := plMat_isOGRel b (hcob s) r
          have h0 : plMat b (fun _ _ => (0 : k)) r = fun _ => 0 := funext (plMat_zero b r)
          have hsub : plMat b (fun r' α => vu (Sum.inl ((s, r'), α)) - u s r' α) r =
              fun α => plMat b (fun r' β => vu (Sum.inl ((s, r'), β))) r α - plMat b (u s) r α :=
            funext (plMat_sub b _ _ r)
          rw [h0, hsub] at h1
          have h2 : IsOGRel k (d + 1) s (plMat b (fun r' β => vu (Sum.inl ((s, r'), β))) r) (plMat b (u s) r) := by
            obtain ⟨h, hh, he⟩ := h1; exact ⟨h, hh, fun α => by simpa only [sub_zero_k] using he α⟩
          exact isOGRel_trans h2 ((huSec s).2 r)
        | succ q' =>
          obtain ⟨t, htOP, hct⟩ := hcob
          refine ⟨fun s => plMat b (t s),
            fun s => ⟨fun r => plMat_isOP5 b (htOP s) r, fun r => plMat_comp_zero b (htOP s) r⟩,
            fun s r => ?_⟩
          have h1 := plMat_isOGRel b (hct s) r
          have hsub : plMat b (fun r' α => vu (Sum.inl ((s, r'), α)) - u s r' α) r =
              fun α => plMat b (fun r' β => vu (Sum.inl ((s, r'), β))) r α - plMat b (u s) r α :=
            funext (plMat_sub b _ _ r)
          have hcd : plMat b (cechDiff4 t s) r = cechDiff4 (fun s' => plMat b (t s')) s r :=
            funext (plMat_cechDiff4 b t s r)
          rw [hsub, hcd] at h1
          have h2 := isOGRel_add h1 ((huSec s).2 r)
          have hlhs : (fun α => (plMat b (fun r' β => vu (Sum.inl ((s, r'), β))) r α - plMat b (u s) r α) +
              plMat b (u s) r α) = plMat b (fun r' β => vu (Sum.inl ((s, r'), β))) r :=
            funext (fun α => sub_add_cancel _ _)
          have hrhs : (fun α => cechDiff4 (fun s' => plMat b (t s')) s r α + 0) =
              cechDiff4 (fun s' => plMat b (t s')) s r := funext (fun α => add_zero _)
          rw [hlhs, hrhs] at h2; exact h2 }
  have hpi2_surj : ∀ (u : ι2 → k), plCocycle k b d (q + 1) (fun s r α => u ((s, r), α)) →
      ∃ vu, Z_lift vu ∧ plCoboundary k b d (q + 1) (fun s r α => u ((s, r), α) - pi2.fn vu ((s, r), α)) := by
    intro (u : ι2 → k) hu
    have hu_og : IsOG4Cocycle k d (q + 1) (fun s r α => u ((s, r), α)) :=
      ⟨fun s r => (hu.1 s).1 r, hu.2⟩
    obtain ⟨v, hvOP, hcv⟩ := og4_zero_of_dimO_zero (q + 1) d hO1 _ hu_og
    let vu : ιL → k := fun
      | Sum.inl ((s, r), α) => v s r α
      | Sum.inr p => u p
    refine ⟨vu, ⟨hvOP, hu, fun s r => isOGRel_symm (hcv s r)⟩, ?_⟩
    refine ⟨fun _ _ _ => 0, fun s => plSec_zero b d s, fun s r => ?_⟩
    have h0 : (fun α => u ((s, r), α) - pi2.fn vu ((s, r), α)) = fun _ => 0 := funext (fun _ => sub_self _)
    dsimp only; rw [h0, cechDiff4_zero]; exact isOGRel_refl d s _
  have hpi1_inj : ∀ vu, Z_lift vu →
      plCoboundary k (!b) (d + 1) q (fun s r α => pi1.fn vu ((s, r), α)) → B_lift vu := by
    intro vu hvu hcob
    refine ⟨hvu, ?_⟩
    cases q with
    | zero =>
      refine ⟨fun s r α => vu (Sum.inl ((s, r), α)),
        fun s => ⟨hvu.1 s, hcob s⟩,
        fun s r => isOGRel_symm (hvu.2.2 s r)⟩
    | succ q' =>
      obtain ⟨w₀, hw₀Sec, hcw₀⟩ := hcob
      obtain ⟨t, htOP, htm⟩ := pl_lift_cochain b d q' w₀ hw₀Sec
      refine ⟨fun s r α => vu (Sum.inl ((s, r), α)) - cechDiff4 t s r α,
        fun s => ⟨fun r => isOP5_sub (hvu.1 s r) (by
            change IsOP5 k d s (fun α => altSum (fun j : Fin (q' + 2) => t (s.face j) r α))
            simp only [altSum_eq_finSum_signPow]
            exact isOP5_linComb (fun j => signPow j.val) (fun j =>
              isOP5_of_face_verts (htOP (s.face j) r) (fun a ⟨i, hi⟩ => ⟨_, hi⟩))),
          fun r => by
            have hsub : plMat b (fun r' α => vu (Sum.inl ((s, r'), α)) - cechDiff4 t s r' α) r =
                fun α => plMat b (fun r' β => vu (Sum.inl ((s, r'), β))) r α - plMat b (cechDiff4 t s) r α :=
              funext (plMat_sub b _ _ r)
            have hcd : plMat b (cechDiff4 t s) r = cechDiff4 (fun s' => plMat b (t s')) s r :=
              funext (plMat_cechDiff4 b t s r)
            rw [hsub, hcd]
            have h1 := isOGRel_trans (hcw₀ s r) (isOGRel_symm (isOGRel_cechDiff4 (fun s' r' => htm s' r') s r))
            obtain ⟨h, hh, he⟩ := h1
            exact ⟨h, hh, fun α => by rw [sub_zero_k]; exact he α⟩⟩,
        fun s r => by
          have heq : cechDiff4 (fun s' r' α => vu (Sum.inl ((s', r'), α)) - cechDiff4 t s' r' α) s r =
              cechDiff4 (fun s' r' α => vu (Sum.inl ((s', r'), α))) s r := by
            funext α; rw [cechDiff4_sub, cechDiff4_cechDiff4, sub_zero_k]
          rw [heq]; exact isOGRel_symm (hvu.2.2 s r)⟩
  have hpi1_surj : ∀ (w : ι1 → k), plCocycle k (!b) (d + 1) q (fun s r α => w ((s, r), α)) →
      ∃ vu, Z_lift vu ∧ plCoboundary k (!b) (d + 1) q (fun s r α => w ((s, r), α) - pi1.fn vu ((s, r), α)) := by
    intro w hw
    obtain ⟨v, hvOP, hvm⟩ := pl_lift_cochain b d q (fun s r α => w ((s, r), α)) hw.1
    let vu : ιL → k := fun
      | Sum.inl ((s, r), α) => v s r α
      | Sum.inr ((s, r), α) => cechDiff4 v s r α
    refine ⟨vu, ⟨hvOP, ⟨fun s => ⟨fun r => by
        change IsOP5 k d s (fun α => altSum (fun j : Fin (q + 2) => v (s.face j) r α))
        simp only [altSum_eq_finSum_signPow]
        exact isOP5_linComb (fun j => signPow j.val) (fun j =>
          isOP5_of_face_verts (hvOP (s.face j) r) (fun a ⟨i, hi⟩ => ⟨_, hi⟩)),
      fun r => by
        have hcd : plMat b (cechDiff4 v s) r = cechDiff4 (fun s' => plMat b (v s')) s r :=
          funext (plMat_cechDiff4 b v s r)
        rw [hcd]
        exact isOGRel_trans (isOGRel_cechDiff4 hvm s r) (hw.2 s r)⟩,
      fun s r => by
        have h0 : cechDiff4 (cechDiff4 v) s r = fun _ => 0 := funext (cechDiff4_cechDiff4 v s r)
        rw [h0]; exact isOGRel_refl d s _⟩,
      fun s r => isOGRel_refl d s _⟩, ?_⟩
    cases q with
    | zero =>
      intro s r
      obtain ⟨h, hh, he⟩ := isOGRel_symm (hvm s r)
      exact ⟨h, hh, fun α => by rw [sub_zero_k]; exact he α⟩
    | succ q' =>
      refine ⟨fun _ _ _ => 0, fun s => plSec_zero (!b) (d + 1) s, fun s r => ?_⟩
      rw [cechDiff4_zero]
      obtain ⟨h, hh, he⟩ := isOGRel_symm (hvm s r)
      exact ⟨h, hh, fun α => by rw [sub_zero_k]; exact he α⟩
  rw [hasCohomDim4_iff_hasDim, hasCohomDim4_iff_hasDim]
  constructor
  · intro h
    have hL : HasDim k Z_lift B_lift n :=
      hasDim_of_iso_inv hZ_lift (isSubspace_plCoboundary b d (q + 1)) pi2
        (fun _ h1 h2 => ⟨h1, h2⟩) hpi2_surj h
    exact hasDim_of_iso hZ_lift (isSubspace_plCoboundary (!b) (d + 1) q) pi1 hpi1_inj hpi1_surj hL
  · intro h
    have hL : HasDim k Z_lift B_lift n :=
      hasDim_of_iso_inv hZ_lift (isSubspace_plCoboundary (!b) (d + 1) q) pi1 hpi1_inj hpi1_surj h
    exact hasDim_of_iso hZ_lift (isSubspace_plCoboundary b d (q + 1)) pi2
      (fun _ h1 h2 => ⟨h1, h2⟩) hpi2_surj hL

/-- Universal LES Lemma 3a: If `H^0(𝒪_G(d)⁴) = 0`, then `H^0(pl b d) = 0`. -/
private lemma les_deg0_vanish_of_O0_zero {k : Type} [Field k] [DecidableEq k]
    (b : Bool) (d : Int) (hO0 : dimO 0 d = 0) :
    HasCohomDim4 k (plCocycle k b d 0) (plCoboundary k b d 0) 0 := by
  rw [hasCohomDim4_iff_hasDim, hasDim_zero_iff]
  intro u hu
  exact og4_zero_of_dimO_zero 0 d hO0 (fun s r α => u ((s, r), α)) ⟨fun s r => (hu.1 s).1 r, hu.2⟩

/-- Universal LES Lemma 3b: If `H^4(𝒪_G(d)⁴) = 0`, then `H^4(pl (!b) (d + 1)) = 0`. -/
private lemma les_deg4_vanish_of_O4_zero {k : Type} [Field k] [DecidableEq k]
    (b : Bool) (d : Int) (hO4 : dimO 4 d = 0) :
    HasCohomDim4 k (plCocycle k (!b) (d + 1) 4) (plCoboundary k (!b) (d + 1) 4) 0 := by
  rw [hasCohomDim4_iff_hasDim, hasDim_zero_iff]
  intro w hw
  obtain ⟨v, hvOP, hvm⟩ := pl_lift_cochain b d 4 (fun s r α => w ((s, r), α)) hw.1
  have hdv_coc : plCocycle k b d 5 (cechDiff4 v) :=
    ⟨fun s => ⟨fun r => by
        change IsOP5 k d s (fun α => altSum (fun j : Fin 6 => v (s.face j) r α))
        simp only [altSum_eq_finSum_signPow]
        exact isOP5_linComb (fun j => signPow j.val) (fun j =>
          isOP5_of_face_verts (hvOP (s.face j) r) (fun a ⟨i, hi⟩ => ⟨_, hi⟩)),
      fun r => by
        have hcd : plMat b (cechDiff4 v s) r = cechDiff4 (fun s' => plMat b (v s')) s r :=
          funext (plMat_cechDiff4 b v s r)
        rw [hcd]; exact isOGRel_trans (isOGRel_cechDiff4 hvm s r) (hw.2 s r)⟩,
     fun s _ => False.elim (simplex_ge_six_empty (q := 6) (by omega) s)⟩
  have hdv_cob : plCoboundary k b d 5 (cechDiff4 v) := by
    have h5 := les_vanish_ge5 (k := k) b d 5 (Nat.le_refl 5)
    rw [hasCohomDim4_iff_hasDim, hasDim_zero_iff] at h5
    exact h5 (fun p => cechDiff4 v p.1.1 p.1.2 p.2) hdv_coc
  obtain ⟨u, huSec, hcu⟩ := hdv_cob
  have hdiff_coc : IsOG4Cocycle k d 4 (fun s r α => v s r α - u s r α) :=
    ⟨fun s r => isOP5_sub (hvOP s r) ((huSec s).1 r), fun s r => by
      have heq : cechDiff4 (fun s' r' α => v s' r' α - u s' r' α) s r =
          fun α => cechDiff4 v s r α - cechDiff4 u s r α := funext (cechDiff4_sub v u s r)
      rw [heq]
      obtain ⟨h, hh, he⟩ := hcu s r
      exact ⟨h, hh, fun α => by rw [sub_zero_k]; exact he α⟩⟩
  obtain ⟨t, htOP, hct⟩ := og4_zero_of_dimO_zero 4 d hO4 _ hdiff_coc
  refine ⟨fun s => plMat b (t s),
    fun s => ⟨fun r => plMat_isOP5 b (htOP s) r, fun r => plMat_comp_zero b (htOP s) r⟩,
    fun s r => ?_⟩
  have h1 := plMat_isOGRel b (hct s) r
  have hsub : plMat b (fun r' α => v s r' α - u s r' α) r =
      fun α => plMat b (v s) r α - plMat b (u s) r α := funext (plMat_sub b _ _ r)
  have hcd : plMat b (cechDiff4 t s) r = cechDiff4 (fun s' => plMat b (t s')) s r :=
    funext (plMat_cechDiff4 b t s r)
  rw [hsub, hcd] at h1
  have h2 := isOGRel_add h1 ((huSec s).2 r)
  have hlhs : (fun α => (plMat b (v s) r α - plMat b (u s) r α) + plMat b (u s) r α) = plMat b (v s) r :=
    funext (fun α => sub_add_cancel _ _)
  have hrhs : (fun α => cechDiff4 (fun s' => plMat b (t s')) s r α + 0) =
      cechDiff4 (fun s' => plMat b (t s')) s r := funext (fun α => add_zero _)
  rw [hlhs, hrhs] at h2
  exact isOGRel_trans (isOGRel_symm (hvm s r)) h2

/-- Universal LES Lemma 4a: Degree-0 short exact sequence when `H^1(pl b d) = 0`. -/
private lemma les_deg0_ses {k : Type} [Field k] [DecidableEq k]
    (b : Bool) (d : Int) {n₁ : Nat}
    (h1 : HasCohomDim4 k (plCocycle k b d 1) (plCoboundary k b d 1) 0)
    (h0 : HasCohomDim4 k (plCocycle k b d 0) (plCoboundary k b d 0) n₁) :
    n₁ ≤ 4 * dimO 0 d ∧
    HasCohomDim4 k (plCocycle k (!b) (d + 1) 0) (plCoboundary k (!b) (d + 1) 0) (4 * dimO 0 d - n₁) := by
  let ι := (Simplex 0 × Fin 4) × Exp6
  let Z1 : (ι → k) → Prop := fun f => plCocycle k b d 0 (fun s r α => f ((s, r), α))
  let B1 : (ι → k) → Prop := fun f => plCoboundary k b d 0 (fun s r α => f ((s, r), α))
  let Z2 : (ι → k) → Prop := fun f => IsOG4Cocycle k d 0 (fun s r α => f ((s, r), α))
  let B2 : (ι → k) → Prop := fun f => IsOG4Coboundary k d 0 (fun s r α => f ((s, r), α))
  let Z3 : (ι → k) → Prop := fun f => plCocycle k (!b) (d + 1) 0 (fun s r α => f ((s, r), α))
  let B3 : (ι → k) → Prop := fun f => plCoboundary k (!b) (d + 1) 0 (fun s r α => f ((s, r), α))
  let fMap : LinMap k Z1 B1 Z2 B2 :=
    { fn := fun u => u
      map_add := fun _ _ _ => rfl
      map_smul := fun _ _ _ => rfl
      map_Z := fun _ hu => ⟨fun s r => (hu.1 s).1 r, hu.2⟩
      map_B := fun _ hu => hu }
  let gMap : LinMap k Z2 B2 Z3 B3 :=
    { fn := fun v p => plMat b (fun r α => v ((p.1.1, r), α)) p.1.2 p.2
      map_add := fun _ _ ⟨⟨_, r⟩, α⟩ => plMat_add b _ _ r α
      map_smul := fun a _ ⟨⟨_, r⟩, α⟩ => plMat_smul b a _ r α
      map_Z := fun v hv =>
        ⟨fun s => ⟨fun r => plMat_isOP5 b (hv.1 s) r, fun r => plMat_comp_zero b (hv.1 s) r⟩,
         fun s r => by
           have hcd : cechDiff4 (fun t => plMat b (fun r' β => v ((t, r'), β))) s r =
               plMat b (cechDiff4 (fun t r' β => v ((t, r'), β)) s) r :=
             (funext (plMat_cechDiff4 b _ s r)).symm
           have h0' : plMat b (fun _ _ => (0 : k)) r = fun _ => 0 := funext (plMat_zero b r)
           rw [hcd, ← h0']; exact plMat_isOGRel b (hv.2 s) r⟩
      map_B := fun v hv s r => by
        have h0' : plMat b (fun _ _ => (0 : k)) r = fun _ => 0 := funext (plMat_zero b r)
        rw [← h0']; exact plMat_isOGRel b (hv s) r }
  have hres := hasDim_ses_right (isSubspace_plCocycle b d 0) (isSubspace_IsOG4Cocycle d 0)
    (isSubspace_IsOG4Coboundary d 0) (isSubspace_plCoboundary (!b) (d + 1) 0) fMap gMap
    (fun u hu s r => (hu.1 s).2 r)
    (fun _ _ hfu => hfu)
    (fun v hv hgv => ⟨v, ⟨fun s => ⟨hv.1 s, hgv s⟩, hv.2⟩, fun s r => by
      have h0' : (fun α => v ((s, r), α) - v ((s, r), α)) = fun _ => 0 := funext (fun _ => sub_self _)
      change IsOGRel k d s (fun α => v ((s, r), α) - v ((s, r), α)) (fun _ => 0)
      rw [h0']; exact isOGRel_refl d s _⟩)
    (fun w hw => by
      obtain ⟨v, hvOP, hvm⟩ := pl_lift_cochain b d 0 (fun s r α => w ((s, r), α)) hw.1
      have hdv_coc : plCocycle k b d 1 (cechDiff4 v) :=
        ⟨fun s => ⟨fun r => by
            change IsOP5 k d s (fun α => altSum (fun j : Fin 2 => v (s.face j) r α))
            simp only [altSum_eq_finSum_signPow]
            exact isOP5_linComb (fun j => signPow j.val) (fun j =>
              isOP5_of_face_verts (hvOP (s.face j) r) (fun a ⟨i, hi⟩ => ⟨_, hi⟩)),
          fun r => by
            have hcd : plMat b (cechDiff4 v s) r = cechDiff4 (fun s' => plMat b (v s')) s r :=
              funext (plMat_cechDiff4 b v s r)
            rw [hcd]; exact isOGRel_trans (isOGRel_cechDiff4 hvm s r) (hw.2 s r)⟩,
         fun s r => by
           have h0' : cechDiff4 (cechDiff4 v) s r = fun _ => 0 := funext (cechDiff4_cechDiff4 v s r)
           rw [h0']; exact isOGRel_refl d s _⟩
      have hdv_cob : plCoboundary k b d 1 (cechDiff4 v) := by
        rw [hasCohomDim4_iff_hasDim, hasDim_zero_iff] at h1
        exact h1 (fun p => cechDiff4 v p.1.1 p.1.2 p.2) hdv_coc
      obtain ⟨u, huSec, hcu⟩ := hdv_cob
      refine ⟨fun p => v p.1.1 p.1.2 p.2 - u p.1.1 p.1.2 p.2,
        ⟨fun s r => isOP5_sub (hvOP s r) ((huSec s).1 r), fun s r => by
          have heq : cechDiff4 (fun s' r' α => v s' r' α - u s' r' α) s r =
              fun α => cechDiff4 v s r α - cechDiff4 u s r α := funext (cechDiff4_sub v u s r)
          rw [heq]
          obtain ⟨h, hh, he⟩ := hcu s r
          exact ⟨h, hh, fun α => by rw [sub_zero_k]; exact he α⟩⟩,
        fun s r => by
          have hsub : plMat b (fun r' α => v s r' α - u s r' α) r =
              fun α => plMat b (v s) r α - plMat b (u s) r α := funext (plMat_sub b _ _ r)
          have hrel1 : IsOGRel k (d + 1) s (fun α => w ((s, r), α)) (plMat b (v s) r) :=
            isOGRel_symm (hvm s r)
          have hrel2 : IsOGRel k (d + 1) s (plMat b (v s) r)
              (fun α => plMat b (v s) r α - plMat b (u s) r α) := by
            obtain ⟨h', hh', he'⟩ := (huSec s).2 r
            refine ⟨h', hh', fun α => ?_⟩
            have := he' α
            dsimp only
            rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg,
                add_comm (plMat b (u s) r α) (-(plMat b (v s) r α)), ← add_assoc, add_neg_cancel, zero_add]
            simpa only [sub_zero_k] using this
          have hrel := isOGRel_trans hrel1 hrel2
          obtain ⟨h', hh', he'⟩ := hrel
          refine ⟨h', hh', fun α => ?_⟩
          change (w ((s, r), α) - plMat b (fun r' β => v s r' β - u s r' β) r α) - 0 = mulQ h' α
          rw [sub_zero_k, hsub]; exact he' α⟩)
    ((hasCohomDim4_iff_hasDim _ _ _).mp h0)
    ((hasCohomDim4_iff_hasDim _ _ _).mp (cohom_OG4 0 d))
  exact ⟨hres.1, (hasCohomDim4_iff_hasDim _ _ _).mpr hres.2⟩

/-- Universal LES Lemma 4b: Degree-4 short exact sequence when `H^3(pl (!b) (d + 1)) = 0`. -/
private lemma les_deg4_ses {k : Type} [Field k] [DecidableEq k]
    (b : Bool) (d : Int) {n₃ : Nat}
    (h3 : HasCohomDim4 k (plCocycle k (!b) (d + 1) 3) (plCoboundary k (!b) (d + 1) 3) 0)
    (h4 : HasCohomDim4 k (plCocycle k (!b) (d + 1) 4) (plCoboundary k (!b) (d + 1) 4) n₃) :
    n₃ ≤ 4 * dimO 4 d ∧
    HasCohomDim4 k (plCocycle k b d 4) (plCoboundary k b d 4) (4 * dimO 4 d - n₃) := by
  let ι := (Simplex 4 × Fin 4) × Exp6
  let Z1 : (ι → k) → Prop := fun f => plCocycle k b d 4 (fun s r α => f ((s, r), α))
  let B1 : (ι → k) → Prop := fun f => plCoboundary k b d 4 (fun s r α => f ((s, r), α))
  let Z2 : (ι → k) → Prop := fun f => IsOG4Cocycle k d 4 (fun s r α => f ((s, r), α))
  let B2 : (ι → k) → Prop := fun f => IsOG4Coboundary k d 4 (fun s r α => f ((s, r), α))
  let Z3 : (ι → k) → Prop := fun f => plCocycle k (!b) (d + 1) 4 (fun s r α => f ((s, r), α))
  let B3 : (ι → k) → Prop := fun f => plCoboundary k (!b) (d + 1) 4 (fun s r α => f ((s, r), α))
  let fMap : LinMap k Z1 B1 Z2 B2 :=
    { fn := fun u => u
      map_add := fun _ _ _ => rfl
      map_smul := fun _ _ _ => rfl
      map_Z := fun _ hu => ⟨fun s r => (hu.1 s).1 r, hu.2⟩
      map_B := fun _ ⟨u, huSec, hcu⟩ => ⟨u, fun s r => (huSec s).1 r, hcu⟩ }
  let gMap : LinMap k Z2 B2 Z3 B3 :=
    { fn := fun v p => plMat b (fun r α => v ((p.1.1, r), α)) p.1.2 p.2
      map_add := fun _ _ ⟨⟨_, r⟩, α⟩ => plMat_add b _ _ r α
      map_smul := fun a _ ⟨⟨_, r⟩, α⟩ => plMat_smul b a _ r α
      map_Z := fun v hv =>
        ⟨fun s => ⟨fun r => plMat_isOP5 b (hv.1 s) r, fun r => plMat_comp_zero b (hv.1 s) r⟩,
         fun s r => by
           have hcd : cechDiff4 (fun t => plMat b (fun r' β => v ((t, r'), β))) s r =
               plMat b (cechDiff4 (fun t r' β => v ((t, r'), β)) s) r :=
             (funext (plMat_cechDiff4 b _ s r)).symm
           have h0' : plMat b (fun _ _ => (0 : k)) r = fun _ => 0 := funext (plMat_zero b r)
           rw [hcd, ← h0']; exact plMat_isOGRel b (hv.2 s) r⟩
      map_B := fun _ ⟨t, htOP, hct⟩ =>
        ⟨fun s => plMat b (t s),
         fun s => ⟨fun r => plMat_isOP5 b (htOP s) r, fun r => plMat_comp_zero b (htOP s) r⟩,
         fun s r => by
           have hcd : plMat b (cechDiff4 t s) r = cechDiff4 (fun s' => plMat b (t s')) s r :=
             funext (plMat_cechDiff4 b t s r)
           rw [← hcd]; exact plMat_isOGRel b (hct s) r⟩ }
  have hres := hasDim_ses_left (isSubspace_plCocycle b d 4) (isSubspace_IsOG4Cocycle d 4)
    (isSubspace_IsOG4Coboundary d 4) (isSubspace_plCoboundary (!b) (d + 1) 4) fMap gMap
    (fun u hu => ⟨fun _ _ _ => 0, fun s => plSec_zero (!b) (d + 1) s, fun s r => by
      rw [cechDiff4_zero]; exact (hu.1 s).2 r⟩)
    (fun u hu ⟨v, hvOP, hcv⟩ => by
      have hmv_coc : plCocycle k (!b) (d + 1) 3 (fun s => plMat b (v s)) :=
        ⟨fun s => ⟨fun r => plMat_isOP5 b (hvOP s) r, fun r => plMat_comp_zero b (hvOP s) r⟩,
         fun s r => by
           have hcd : cechDiff4 (fun s' => plMat b (v s')) s r = plMat b (cechDiff4 v s) r :=
             (funext (plMat_cechDiff4 b v s r)).symm
           rw [hcd]
           exact isOGRel_trans (plMat_isOGRel b (fun r' => isOGRel_symm (hcv s r')) r) ((hu.1 s).2 r)⟩
      have hmv_cob : plCoboundary k (!b) (d + 1) 3 (fun s => plMat b (v s)) := by
        rw [hasCohomDim4_iff_hasDim, hasDim_zero_iff] at h3
        exact h3 (fun p => plMat b (v p.1.1) p.1.2 p.2) hmv_coc
      obtain ⟨w₀, hw₀Sec, hcw₀⟩ := hmv_cob
      obtain ⟨t, htOP, htm⟩ := pl_lift_cochain b d 2 w₀ hw₀Sec
      refine ⟨fun s r α => v s r α - cechDiff4 t s r α,
        fun s => ⟨fun r => isOP5_sub (hvOP s r) (by
            change IsOP5 k d s (fun α => altSum (fun j : Fin 4 => t (s.face j) r α))
            simp only [altSum_eq_finSum_signPow]
            exact isOP5_linComb (fun j => signPow j.val) (fun j =>
              isOP5_of_face_verts (htOP (s.face j) r) (fun a ⟨i, hi⟩ => ⟨_, hi⟩))),
          fun r => by
            have hsub : plMat b (fun r' α => v s r' α - cechDiff4 t s r' α) r =
                fun α => plMat b (v s) r α - plMat b (cechDiff4 t s) r α := funext (plMat_sub b _ _ r)
            have hcd : plMat b (cechDiff4 t s) r = cechDiff4 (fun s' => plMat b (t s')) s r :=
              funext (plMat_cechDiff4 b t s r)
            rw [hsub, hcd]
            have h1 := isOGRel_trans (hcw₀ s r) (isOGRel_symm (isOGRel_cechDiff4 htm s r))
            obtain ⟨h, hh, he⟩ := h1
            exact ⟨h, hh, fun α => by rw [sub_zero_k]; exact he α⟩⟩,
        fun s r => by
          have heq : cechDiff4 (fun s' r' α => v s' r' α - cechDiff4 t s' r' α) s r = cechDiff4 v s r := by
            funext α; rw [cechDiff4_sub, cechDiff4_cechDiff4, sub_zero_k]
          rw [heq]; exact hcv s r⟩)
    (fun v hv ⟨w₀, hw₀Sec, hcw₀⟩ => by
      obtain ⟨t, htOP, htm⟩ := pl_lift_cochain b d 3 w₀ hw₀Sec
      refine ⟨fun p => v p - cechDiff4 t p.1.1 p.1.2 p.2,
        ⟨fun s => ⟨fun r => isOP5_sub (hv.1 s r) (by
            change IsOP5 k d s (fun α => altSum (fun j : Fin 5 => t (s.face j) r α))
            simp only [altSum_eq_finSum_signPow]
            exact isOP5_linComb (fun j => signPow j.val) (fun j =>
              isOP5_of_face_verts (htOP (s.face j) r) (fun a ⟨i, hi⟩ => ⟨_, hi⟩))),
          fun r => by
            have hsub : plMat b (fun r' α => v ((s, r'), α) - cechDiff4 t s r' α) r =
                fun α => plMat b (fun r' β => v ((s, r'), β)) r α - plMat b (cechDiff4 t s) r α :=
              funext (plMat_sub b _ _ r)
            have hcd : plMat b (cechDiff4 t s) r = cechDiff4 (fun s' => plMat b (t s')) s r :=
              funext (plMat_cechDiff4 b t s r)
            rw [hsub, hcd]
            have h1 := isOGRel_trans (hcw₀ s r) (isOGRel_symm (isOGRel_cechDiff4 htm s r))
            obtain ⟨h, hh, he⟩ := h1
            exact ⟨h, hh, fun α => by rw [sub_zero_k]; exact he α⟩⟩,
         fun s r => by
           have heq : cechDiff4 (fun s' r' α => v ((s', r'), α) - cechDiff4 t s' r' α) s r =
               cechDiff4 (fun s' r' α => v ((s', r'), α)) s r := by
             funext α; rw [cechDiff4_sub, cechDiff4_cechDiff4, sub_zero_k]
           rw [heq]; exact hv.2 s r⟩,
        ⟨t, htOP, fun s r => by
          have heq : (fun α => v ((s, r), α) - (v ((s, r), α) - cechDiff4 t s r α)) = cechDiff4 t s r :=
            funext (fun α => sub_sub_cancel_k _ _)
          change IsOGRel k d s (fun α => v ((s, r), α) - (v ((s, r), α) - cechDiff4 t s r α)) (cechDiff4 t s r)
          rw [heq]; exact isOGRel_refl d s _⟩⟩)
    (fun w hw => by
      obtain ⟨v, hvOP, hvm⟩ := pl_lift_cochain b d 4 (fun s r α => w ((s, r), α)) hw.1
      have hdv_coc : plCocycle k b d 5 (cechDiff4 v) :=
        ⟨fun s => ⟨fun r => by
            change IsOP5 k d s (fun α => altSum (fun j : Fin 6 => v (s.face j) r α))
            simp only [altSum_eq_finSum_signPow]
            exact isOP5_linComb (fun j => signPow j.val) (fun j =>
              isOP5_of_face_verts (hvOP (s.face j) r) (fun a ⟨i, hi⟩ => ⟨_, hi⟩)),
          fun r => by
            have hcd : plMat b (cechDiff4 v s) r = cechDiff4 (fun s' => plMat b (v s')) s r :=
              funext (plMat_cechDiff4 b v s r)
            rw [hcd]; exact isOGRel_trans (isOGRel_cechDiff4 hvm s r) (hw.2 s r)⟩,
         fun s _ => False.elim (simplex_ge_six_empty (q := 6) (by omega) s)⟩
      have hdv_cob : plCoboundary k b d 5 (cechDiff4 v) := by
        have h5 := les_vanish_ge5 (k := k) b d 5 (Nat.le_refl 5)
        rw [hasCohomDim4_iff_hasDim, hasDim_zero_iff] at h5
        exact h5 (fun p => cechDiff4 v p.1.1 p.1.2 p.2) hdv_coc
      obtain ⟨u, huSec, hcu⟩ := hdv_cob
      refine ⟨fun p => v p.1.1 p.1.2 p.2 - u p.1.1 p.1.2 p.2,
        ⟨fun s r => isOP5_sub (hvOP s r) ((huSec s).1 r), fun s r => by
          have heq : cechDiff4 (fun s' r' α => v s' r' α - u s' r' α) s r =
              fun α => cechDiff4 v s r α - cechDiff4 u s r α := funext (cechDiff4_sub v u s r)
          rw [heq]
          obtain ⟨h, hh, he⟩ := hcu s r
          exact ⟨h, hh, fun α => by rw [sub_zero_k]; exact he α⟩⟩,
        ⟨fun _ _ _ => 0, fun s => plSec_zero (!b) (d + 1) s, fun s r => by
          rw [cechDiff4_zero]
          have hsub : plMat b (fun r' α => v s r' α - u s r' α) r =
              fun α => plMat b (v s) r α - plMat b (u s) r α := funext (plMat_sub b _ _ r)
          have hrel1 : IsOGRel k (d + 1) s (fun α => w ((s, r), α)) (plMat b (v s) r) :=
            isOGRel_symm (hvm s r)
          have hrel2 : IsOGRel k (d + 1) s (plMat b (v s) r)
              (fun α => plMat b (v s) r α - plMat b (u s) r α) := by
            obtain ⟨h', hh', he'⟩ := (huSec s).2 r
            refine ⟨h', hh', fun α => ?_⟩
            have := he' α
            dsimp only
            rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg,
                add_comm (plMat b (u s) r α) (-(plMat b (v s) r α)), ← add_assoc, add_neg_cancel, zero_add]
            simpa only [sub_zero_k] using this
          obtain ⟨h', hh', he'⟩ := isOGRel_trans hrel1 hrel2
          refine ⟨h', hh', fun α => ?_⟩
          change (w ((s, r), α) - plMat b (fun r' β => v s r' β - u s r' β) r α) - 0 = mulQ h' α
          rw [sub_zero_k, hsub]; exact he' α⟩⟩)
    ((hasCohomDim4_iff_hasDim _ _ _).mp (cohom_OG4 4 d))
    ((hasCohomDim4_iff_hasDim _ _ _).mp h4)
  exact ⟨hres.1, (hasCohomDim4_iff_hasDim _ _ _).mpr hres.2⟩

/-! ## Section 6: Base Cases, Vanishing Strip, Induction, and Main Theorem -/

private def unitExp (a : Fin 6) : Exp6 := fun i => if i = a then 1 else 0
private def pairExp (a b : Fin 6) : Exp6 := fun i => (if i = a then 1 else 0) + (if i = b then 1 else 0)

private lemma isOG_lift_global_OP5 {k : Type} [Field k] [DecidableEq k] (d : Int)
    {c : Simplex 0 → Exp6 → k} (hc : IsOGCocycle k d 0 c) :
    ∃ P : Exp6 → k,
      (∀ s : Simplex 0, IsOP5 k d s P) ∧
      (∀ α, P α ≠ 0 → ∀ a : Fin 6, 0 ≤ α a) ∧
      (∀ s : Simplex 0, IsOGRel k d s (c s) P) := by
  have hex_pair : ∀ p : Fin 36, ∃ h : Exp6 → k,
      ∀ (e : Simplex 1), (e.verts 0).val * 6 + (e.verts 1).val = p.val →
        IsOP5 k (d - 2) e h ∧ ∀ α : Exp6, cechDiff1 c e α = mulQ h α := by
    intro p
    by_cases hlt : p.val / 6 < p.val % 6
    · let e : Simplex 1 := edge1 ⟨p.val / 6, by omega⟩ ⟨p.val % 6, by omega⟩ hlt
      obtain ⟨h, hh, hrel⟩ := hc.2 e
      refine ⟨h, fun e' he' => ?_⟩
      have heq : e' = e := simplex_ext (funext (fun i => by
        have hv0 : (e'.verts 0).val = p.val / 6 := by have := (e'.verts 1).isLt; omega
        have hv1 : (e'.verts 1).val = p.val % 6 := by have := (e'.verts 1).isLt; omega
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact Fin.ext hv0
        · have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
          subst hj; exact Fin.ext hv1))
      rw [heq]; exact ⟨hh, fun α => by simpa only [sub_zero_k] using hrel α⟩
    · refine ⟨fun _ => 0, fun e' he' => ?_⟩
      have hsm := e'.strictMono 0 1 (by decide)
      have h1 := (e'.verts 1).isLt
      have hdiv : (e'.verts 0).val = p.val / 6 := by omega
      have hmod : (e'.verts 1).val = p.val % 6 := by omega
      omega
  obtain ⟨hArr, hhArr⟩ := fin_exists_choice hex_pair
  let h : Simplex 1 → Exp6 → k := fun e =>
    hArr ⟨(e.verts 0).val * 6 + (e.verts 1).val, by have := (e.verts 0).isLt; have := (e.verts 1).isLt; omega⟩
  have hh_spec : ∀ e : Simplex 1, IsOP5 k (d - 2) e (h e) ∧ ∀ α : Exp6, cechDiff1 c e α = mulQ (h e) α :=
    fun e => hhArr ⟨(e.verts 0).val * 6 + (e.verts 1).val, by have := (e.verts 0).isLt; have := (e.verts 1).isLt; omega⟩ e rfl
  have hcoc : IsOP5Cocycle k (d - 2) 1 h := by
    refine ⟨fun e => (hh_spec e).1, fun s α => ?_⟩
    have hmul0 : ∀ β : Exp6, mulQ (cechDiff1 h s) β = 0 := by
      intro β
      rw [← cechDiff1_mulQ h s β]
      have hcongr : cechDiff1 (fun t γ => mulQ (h t) γ) s β = cechDiff1 (cechDiff1 c) s β := by
        simp only [cechDiff1, altSum_eq_finSum_signPow]
        exact finSum_congr (fun j => by
          have hj := (hh_spec (s.face j)).2 β
          simp only [cechDiff1, altSum_eq_finSum_signPow] at hj
          rw [hj])
      rw [hcongr]; exact cechDiff1_cechDiff1 c s β
    have hOP : IsOP5 k (d - 2) s (cechDiff1 h s) := by
      change IsOP5 k (d - 2) s (fun α => altSum (fun j : Fin 3 => h (s.face j) α))
      simp only [altSum_eq_finSum_signPow]
      exact isOP5_linComb (fun j => signPow j.val) (fun j =>
        isOP5_of_face_verts (hh_spec (s.face j)).1 (fun a ⟨t, ht⟩ => ⟨_, ht⟩))
    exact mulQ_inj hOP hmul0 α
  have hcob : IsOP5Coboundary k (d - 2) 1 h := by
    have h0 := (hasDim_zero_iff).mp ((hasCohomDim1_iff_hasDim _ _ 0).mp (by
      have hc1 := cohom_OP5 (k := k) 1 (d - 2)
      have hdim0 : dimOP5 1 (d - 2) = 0 := rfl
      rw [hdim0] at hc1; exact hc1))
    exact h0 (fun p => h p.1 p.2) hcoc
  obtain ⟨b, hbOP, hcb⟩ := hcob
  have hv_coc : IsOP5Cocycle k d 0 (fun s α => c s α - mulQ (b s) α) := by
    refine ⟨fun s => isOP5_sub (hc.1 s) (isOP5_mulQ (hbOP s)), fun s α => ?_⟩
    have hsub : cechDiff1 (fun t β => c t β - mulQ (b t) β) s α =
        cechDiff1 c s α - cechDiff1 (fun t β => mulQ (b t) β) s α := by
      simp only [cechDiff1, altSum_eq_finSum_signPow, ← finSum_sub]
      exact finSum_congr (fun j => mul_sub _ _ _)
    rw [hsub, cechDiff1_mulQ b s α, (hh_spec s).2 α]
    have heq : h s = cechDiff1 b s := funext (hcb s)
    rw [heq, sub_self]
  have hconst := (isOP5Cocycle_zero_const _ hv_coc).1
  have hnonneg := (isOP5Cocycle_zero_const _ hv_coc).2
  let P : Exp6 → k := fun α => c (vert0 0) α - mulQ (b (vert0 0)) α
  refine ⟨P, fun s => ?_, fun α hne => hnonneg (vert0 0) α hne, fun s => ?_⟩
  · have heq : P = fun α => c s α - mulQ (b s) α := funext (fun α => hconst (vert0 0) s α)
    rw [heq]; exact hv_coc.1 s
  · refine ⟨b s, hbOP s, fun α => ?_⟩
    change c s α - (c (vert0 0) α - mulQ (b (vert0 0)) α) = mulQ (b s) α
    rw [hconst (vert0 0) s α]; exact sub_sub_cancel_k _ _

private lemma global_OP5_isOGRel_zero {k : Type} [Field k] (d : Int) {P : Exp6 → k}
    (hP : ∀ s : Simplex 0, IsOGRel k d s P (fun _ => 0)) :
    ∃ h0 : Exp6 → k, (∀ s : Simplex 0, IsOP5 k (d - 2) s h0) ∧
      (∀ α, h0 α ≠ 0 → ∀ a : Fin 6, 0 ≤ α a) ∧ (∀ α, P α = mulQ h0 α) := by
  obtain ⟨h0, hh0, hv0⟩ := hP (vert0 0)
  have hh0_all : ∀ s : Simplex 0, IsOP5 k (d - 2) s h0 := by
    intro s
    obtain ⟨hs, hhs, hvs⟩ := hP s
    have heq_mul : ∀ α, mulQ h0 α = mulQ hs α := fun α => by
      have h1 := hv0 α; have h2 := hvs α; simp only [sub_zero_k] at h1 h2; rw [← h1, ← h2]
    have heq_h : h0 = hs := funext (mulQ_inj_eq
      (show IsOP5 k (d - 2) sTop h0 from isOP5_of_face_verts hh0 (fun a _ => ⟨a, rfl⟩))
      (show IsOP5 k (d - 2) sTop hs from isOP5_of_face_verts hhs (fun a _ => ⟨a, rfl⟩))
      heq_mul)
    rw [heq_h]; exact hhs
  have hcoc : IsOP5Cocycle k (d - 2) 0 (fun _ α => h0 α) :=
    ⟨hh0_all, fun _ _ => by simp only [cechDiff1, altSum, sub_zero_k, sub_self]⟩
  exact ⟨h0, hh0_all, (isOP5Cocycle_zero_const _ hcoc).2 (vert0 0), fun α => by
    simpa only [sub_zero_k] using hv0 α⟩

private lemma neg_eq_zero_k {k : Type} [Field k] {x : k} (h : -x = 0) : x = 0 := by
  rw [← neg_neg x, h, neg_zero]

private lemma neg_inj_k {k : Type} [Field k] {x y : k} (h : -x = -y) : x = y := by
  rw [← neg_neg x, h, neg_neg]

private lemma global_poly_neg_zero {k : Type} [Field k] [DecidableEq k] {d : Int} (hd : d < 0)
    {P : Exp6 → k} (hOP : IsOP5 k d (vert0 0) P) (hnn : ∀ α, P α ≠ 0 → ∀ a : Fin 6, 0 ≤ α a)
    (α : Exp6) : P α = 0 := by
  by_cases h0 : P α = 0
  · exact h0
  · exfalso
    have hdeg := hOP.2.1 α h0
    have h0' := hnn α h0 0; have h1 := hnn α h0 1; have h2 := hnn α h0 2
    have h3 := hnn α h0 3; have h4 := hnn α h0 4; have h5 := hnn α h0 5
    simp only [expDeg] at hdeg; omega

private lemma global_poly_deg0_support {k : Type} [Field k] [DecidableEq k]
    {P : Exp6 → k} (hOP : IsOP5 k 0 (vert0 0) P) (hnn : ∀ α, P α ≠ 0 → ∀ a : Fin 6, 0 ≤ α a)
    (α : Exp6) (hne : α ≠ fun _ => 0) : P α = 0 := by
  by_cases h0 : P α = 0
  · exact h0
  · exfalso
    apply hne; funext a
    have hdeg := hOP.2.1 α h0
    have h0' := hnn α h0 0; have h1 := hnn α h0 1; have h2 := hnn α h0 2
    have h3 := hnn α h0 3; have h4 := hnn α h0 4; have h5 := hnn α h0 5
    simp only [expDeg] at hdeg
    revert a; refine fin6_cases_lem ?_ ?_ ?_ ?_ ?_ ?_ <;> omega

private lemma global_poly_deg1_support {k : Type} [Field k]
    {P : Exp6 → k} (hOP : IsOP5 k 1 (vert0 0) P) (hnn : ∀ α, P α ≠ 0 → ∀ a : Fin 6, 0 ≤ α a)
    (α : Exp6) (hPne : P α ≠ 0) : ∃ a : Fin 6, α = unitExp a := by
  have hdeg := hOP.2.1 α hPne
  have h0 := hnn α hPne 0; have h1 := hnn α hPne 1; have h2 := hnn α hPne 2
  have h3 := hnn α hPne 3; have h4 := hnn α hPne 4; have h5 := hnn α hPne 5
  simp only [expDeg] at hdeg
  by_cases c0 : α 0 = 1
  · refine ⟨0, funext (fin6_cases_lem ?_ ?_ ?_ ?_ ?_ ?_)⟩ <;> simp only [unitExp, Fin.reduceEq, ↓reduceIte] <;> omega
  by_cases c1 : α 1 = 1
  · refine ⟨1, funext (fin6_cases_lem ?_ ?_ ?_ ?_ ?_ ?_)⟩ <;> simp only [unitExp, Fin.reduceEq, ↓reduceIte] <;> omega
  by_cases c2 : α 2 = 1
  · refine ⟨2, funext (fin6_cases_lem ?_ ?_ ?_ ?_ ?_ ?_)⟩ <;> simp only [unitExp, Fin.reduceEq, ↓reduceIte] <;> omega
  by_cases c3 : α 3 = 1
  · refine ⟨3, funext (fin6_cases_lem ?_ ?_ ?_ ?_ ?_ ?_)⟩ <;> simp only [unitExp, Fin.reduceEq, ↓reduceIte] <;> omega
  by_cases c4 : α 4 = 1
  · refine ⟨4, funext (fin6_cases_lem ?_ ?_ ?_ ?_ ?_ ?_)⟩ <;> simp only [unitExp, Fin.reduceEq, ↓reduceIte] <;> omega
  · refine ⟨5, funext (fin6_cases_lem ?_ ?_ ?_ ?_ ?_ ?_)⟩ <;> simp only [unitExp, Fin.reduceEq, ↓reduceIte] <;> omega

private lemma mulP_const_at_unit {k : Type} [Field k] (a b : Fin 6)
    {P : Exp6 → k} (hP : ∀ α, α ≠ (fun _ => 0) → P α = 0) :
    mulP a P (unitExp b) = if a = b then P (fun _ => 0) else 0 := by
  simp only [mulP]
  by_cases hab : a = b
  · subst hab
    have heq : expShift1 a (unitExp a) = fun _ => 0 := by
      funext i; simp only [expShift1, unitExp]; by_cases h : i = a <;> simp [h]
    rw [if_pos rfl, heq]
  · rw [if_neg hab]
    apply hP
    intro heq
    have hb := congrFun heq b
    simp only [expShift1, unitExp, ↓reduceIte, Ne.symm hab] at hb
    omega

private lemma mulP_lin_at_pair {k : Type} [Field k] [DecidableEq k] (a x y : Fin 6)
    {P : Exp6 → k} (hnn : ∀ α, P α ≠ 0 → ∀ i : Fin 6, 0 ≤ α i) :
    mulP a P (pairExp x y) =
      if a = x then P (unitExp y) else if a = y then P (unitExp x) else 0 := by
  simp only [mulP]
  by_cases hax : a = x
  · subst hax
    have heq : expShift1 a (pairExp a y) = unitExp y := by
      funext i; simp only [expShift1, pairExp, unitExp]; by_cases h : i = a
      · simp [h]; omega
      · simp [h]
    rw [if_pos rfl, heq]
  · rw [if_neg hax]
    by_cases hay : a = y
    · subst hay
      have heq : expShift1 a (pairExp x a) = unitExp x := by
        funext i; simp only [expShift1, pairExp, unitExp]; by_cases h : i = a <;> simp [h]
      rw [if_pos rfl, heq]
    · rw [if_neg hay]
      by_cases h0 : P (expShift1 a (pairExp x y)) = 0
      · exact h0
      · exfalso
        have hlt := hnn _ h0 a
        simp only [expShift1, pairExp, hax, hay, ↓reduceIte] at hlt
        omega

private lemma mulQ_const_at_pair {k : Type} [Field k] (x y : Fin 6)
    {H : Exp6 → k} (hH : ∀ α, α ≠ (fun _ => 0) → H α = 0) :
    mulQ H (pairExp x y) =
      (if (x = 0 ∧ y = 5) ∨ (x = 5 ∧ y = 0) then H (fun _ => 0) else 0) -
      (if (x = 1 ∧ y = 4) ∨ (x = 4 ∧ y = 1) then H (fun _ => 0) else 0) +
      (if (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then H (fun _ => 0) else 0) := by
  have hterm : ∀ (a b : Fin 6), a ≠ b →
      H (expShift a b (pairExp x y)) = if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then H (fun _ => 0) else 0 := by
    intro a b hab
    by_cases hc : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    · rw [if_pos hc]
      have heq : expShift a b (pairExp x y) = fun _ => 0 := by
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> funext i <;>
          simp only [expShift, pairExp] <;> by_cases h1 : i = x <;> by_cases h2 : i = y <;> simp [h1, h2] <;> omega
      rw [heq]
    · rw [if_neg hc]; apply hH; intro heq
      have h_a := congrFun heq a; have h_b := congrFun heq b
      simp only [expShift, pairExp, ↓reduceIte, hab, Ne.symm hab] at h_a h_b
      by_cases hxa : x = a <;> by_cases hya : y = a <;> by_cases hxb : x = b <;> by_cases hyb : y = b <;>
        simp [hxa, hya, hxb, hyb] at h_a h_b <;> omega
  simp only [mulQ, hterm 0 5 (by decide), hterm 1 4 (by decide), hterm 2 3 (by decide)]

private lemma mulP_ite0 {k : Type} [Field k] (a b : Fin 6) (x : k) :
    mulP a (fun α => if α = (fun _ => 0) then x else 0) (unitExp b) = if a = b then x else 0 := by
  have h := mulP_const_at_unit (k := k) a b (P := fun α => if α = (fun _ => 0) then x else 0) (fun _ hne => if_neg hne)
  simpa only [↓reduceIte] using h

/-- Base Cases 1 & 2: `H^0(pl b 0) = 0` (i.e. `H^0(𝒮(0)) = 0` and `H^0(𝒬(-1)) = 0`). -/
private lemma pl_h0_zero {k : Type} [Field k] [DecidableEq k] (b : Bool) :
    HasCohomDim4 k (plCocycle k b 0 0) (plCoboundary k b 0 0) 0 := by
  rw [hasCohomDim4_iff_hasDim, hasDim_zero_iff]
  intro u hu
  have hlift : ∀ r : Fin 4, ∃ P : Exp6 → k,
      (∀ s : Simplex 0, IsOP5 k 0 s P) ∧
      (∀ α, P α ≠ 0 → ∀ a : Fin 6, 0 ≤ α a) ∧
      (∀ s : Simplex 0, IsOGRel k 0 s (fun α => u ((s, r), α)) P) :=
    fun r => isOG_lift_global_OP5 0 ⟨fun s => (hu.1 s).1 r, fun s => hu.2 s r⟩
  obtain ⟨P, hP⟩ := fin_exists_choice hlift
  have hP0 : ∀ r α, α ≠ (fun _ => 0) → P r α = 0 :=
    fun r => global_poly_deg0_support ((hP r).1 (vert0 0)) (hP r).2.1
  have hm0 : ∀ r : Fin 4, ∀ α : Exp6, plMat b P r α = 0 := by
    intro r
    have hrel : ∀ s : Simplex 0, IsOGRel k 1 s (plMat b P r) (fun _ => 0) := fun s =>
      isOGRel_trans (isOGRel_symm (plMat_isOGRel b (fun r' => (hP r').2.2 s) r)) ((hu.1 s).2 r)
    obtain ⟨h0, hh0OP, hh0nn, hmul⟩ := global_OP5_isOGRel_zero 1 hrel
    have hh0_zero : ∀ β, h0 β = 0 := global_poly_neg_zero (by omega) (hh0OP (vert0 0)) hh0nn
    intro α; rw [hmul α]; simp only [mulQ, hh0_zero, sub_zero_k, add_zero]
  have hc0 : ∀ r : Fin 4, P r (fun _ => 0) = 0 := by
    cases b
    · -- matMtilde P = 0
      have e1 : P 1 (fun _ => 0) = 0 := by
        have h := hm0 0 (unitExp 5)
        simp only [plMat, Bool.false_eq_true, ↓reduceIte, matMtilde,
          mulP_const_at_unit _ _ (hP0 _), Fin.reduceEq, ↓reduceIte, sub_zero_k, add_zero] at h
        exact h
      have e2 : P 2 (fun _ => 0) = 0 := by
        have h := hm0 0 (unitExp 4)
        simp only [plMat, Bool.false_eq_true, ↓reduceIte, matMtilde,
          mulP_const_at_unit _ _ (hP0 _), Fin.reduceEq, ↓reduceIte, zero_sub, add_zero] at h
        exact (neg_eq_zero_k h)
      have e3 : P 3 (fun _ => 0) = 0 := by
        have h := hm0 0 (unitExp 3)
        simp only [plMat, Bool.false_eq_true, ↓reduceIte, matMtilde,
          mulP_const_at_unit _ _ (hP0 _), Fin.reduceEq, ↓reduceIte, sub_zero_k, zero_add] at h
        exact h
      have e0 : P 0 (fun _ => 0) = 0 := by
        have h := hm0 1 (unitExp 5)
        simp only [plMat, Bool.false_eq_true, ↓reduceIte, matMtilde,
          mulP_const_at_unit _ _ (hP0 _), Fin.reduceEq, ↓reduceIte, add_zero, sub_zero_k] at h
        exact (neg_eq_zero_k h)
      exact fin4_cases_lem e0 e1 e2 e3
    · -- matM P = 0
      have e1 : P 1 (fun _ => 0) = 0 := by
        have h := hm0 0 (unitExp 0)
        simp only [plMat, ↓reduceIte, matM,
          mulP_const_at_unit _ _ (hP0 _), Fin.reduceEq, ↓reduceIte, add_zero] at h
        exact h
      have e2 : P 2 (fun _ => 0) = 0 := by
        have h := hm0 0 (unitExp 1)
        simp only [plMat, ↓reduceIte, matM,
          mulP_const_at_unit _ _ (hP0 _), Fin.reduceEq, ↓reduceIte, zero_add, add_zero] at h
        exact h
      have e3 : P 3 (fun _ => 0) = 0 := by
        have h := hm0 0 (unitExp 2)
        simp only [plMat, ↓reduceIte, matM,
          mulP_const_at_unit _ _ (hP0 _), Fin.reduceEq, ↓reduceIte, zero_add] at h
        exact h
      have e0 : P 0 (fun _ => 0) = 0 := by
        have h := hm0 1 (unitExp 0)
        simp only [plMat, ↓reduceIte, matM,
          mulP_const_at_unit _ _ (hP0 _), Fin.reduceEq, ↓reduceIte, add_zero] at h
        exact (neg_eq_zero_k h)
      exact fin4_cases_lem e0 e1 e2 e3
  intro s r
  have hPzero : P r = fun _ => 0 := funext (fun α => by
    by_cases h0 : α = fun _ => 0
    · rw [h0]; exact hc0 r
    · exact hP0 r α h0)
  have hrel := (hP r).2.2 s
  rwa [hPzero] at hrel

/-- Surjectivity of `plMat b : H^0(𝒪_G(0)⁴) → H^0(pl (!b) 1)` for both `b = true` and `b = false`. -/
private lemma pl_deg1_surj {k : Type} [Field k] [DecidableEq k] (b : Bool)
    (w : Simplex 0 → Fin 4 → Exp6 → k) (hw : plCocycle k (!b) 1 0 w) :
    ∃ c : Fin 4 → k, ∀ s : Simplex 0, ∀ r : Fin 4,
      IsOGRel k 1 s (plMat b (fun r' α => if α = (fun _ => 0) then c r' else 0) r) (w s r) := by
  have hlift : ∀ r : Fin 4, ∃ P : Exp6 → k,
      (∀ s : Simplex 0, IsOP5 k 1 s P) ∧
      (∀ α, P α ≠ 0 → ∀ a : Fin 6, 0 ≤ α a) ∧
      (∀ s : Simplex 0, IsOGRel k 1 s (w s r) P) :=
    fun r => isOG_lift_global_OP5 1 ⟨fun s => (hw.1 s).1 r, fun s => hw.2 s r⟩
  obtain ⟨P, hP⟩ := fin_exists_choice hlift
  have hPnn : ∀ r α, P r α ≠ 0 → ∀ a : Fin 6, 0 ≤ α a := fun r => (hP r).2.1
  have hmQ : ∀ r : Fin 4, ∃ H : Exp6 → k,
      (∀ α, α ≠ (fun _ => 0) → H α = 0) ∧ (∀ α, plMat (!b) P r α = mulQ H α) := by
    intro r
    have hrel : ∀ s : Simplex 0, IsOGRel k 2 s (plMat (!b) P r) (fun _ => 0) := fun s =>
      isOGRel_trans (isOGRel_symm (plMat_isOGRel (!b) (fun r' => (hP r').2.2 s) r)) ((hw.1 s).2 r)
    obtain ⟨H, hHOP, hHnn, hmul⟩ := global_OP5_isOGRel_zero 2 hrel
    exact ⟨H, global_poly_deg0_support (hHOP (vert0 0)) hHnn, hmul⟩
  obtain ⟨H, hH⟩ := fin_exists_choice hmQ
  let lam : Fin 4 → k := fun r => H r (fun _ => 0)
  have heval : ∀ (r : Fin 4) (x y : Fin 6),
      plMat (!b) P r (pairExp x y) =
        (if (x = 0 ∧ y = 5) ∨ (x = 5 ∧ y = 0) then lam r else 0) -
        (if (x = 1 ∧ y = 4) ∨ (x = 4 ∧ y = 1) then lam r else 0) +
        (if (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then lam r else 0) := by
    intro r x y
    rw [(hH r).2 (pairExp x y), mulQ_const_at_pair x y (hH r).1]
  have hconst_op : ∀ (c : Fin 4 → k) (r : Fin 4) (α : Exp6),
      α ≠ (fun _ => 0) → (if α = (fun _ => 0) then c r else 0) = 0 :=
    fun _ _ _ hne => if_neg hne
  have hP_eq_of_units : ∀ (c : Fin 4 → k),
      (∀ (r : Fin 4) (a : Fin 6), plMat b (fun r' α => if α = (fun _ => 0) then c r' else 0) r (unitExp a) = P r (unitExp a)) →
      ∀ s r, IsOGRel k 1 s (plMat b (fun r' α => if α = (fun _ => 0) then c r' else 0) r) (w s r) := by
    intro c hunit s r
    have hfun : plMat b (fun r' α => if α = (fun _ => 0) then c r' else 0) r = P r := by
      funext α
      by_cases hP0 : P r α = 0
      · by_cases hM0 : plMat b (fun r' β => if β = (fun _ => 0) then c r' else 0) r α = 0
        · rw [hM0, hP0]
        · have hconstOP : ∀ (s : Simplex 0) (r' : Fin 4),
              IsOP5 k 0 s (fun β => if β = (fun _ => 0) then c r' else 0) := fun s r' =>
            ⟨⟨[fun _ => 0], fun β hne => by
              by_cases h0 : β = fun _ => 0
              · simp only [h0, List.mem_singleton]
              · exact absurd (if_neg h0) hne⟩,
             fun β hne => by
               by_cases h0 : β = fun _ => 0
               · rw [h0]; rfl
               · exact absurd (if_neg h0) hne,
             fun β hne a ha => by
               by_cases h0 : β = fun _ => 0
               · rw [h0] at ha; change (0 : Int) < 0 at ha; omega
               · exact absurd (if_neg h0) hne⟩
          have hMop : IsOP5 k 1 (vert0 0) (plMat b (fun r' β => if β = (fun _ => 0) then c r' else 0) r) :=
            plMat_isOP5 b (hconstOP (vert0 0)) r
          have hMnn : ∀ β, plMat b (fun r' γ => if γ = (fun _ => 0) then c r' else 0) r β ≠ 0 →
              ∀ a : Fin 6, 0 ≤ β a := by
            have hcoc : IsOP5Cocycle k 1 0 (fun _ β => plMat b (fun r' γ => if γ = (fun _ => 0) then c r' else 0) r β) :=
              ⟨fun s => plMat_isOP5 b (hconstOP s) r,
               fun _ _ => by simp only [cechDiff1, altSum, sub_zero_k, sub_self]⟩
            exact (isOP5Cocycle_zero_const _ hcoc).2 (vert0 0)
          obtain ⟨a, rfl⟩ := global_poly_deg1_support hMop hMnn α hM0
          exact hunit r a
      · obtain ⟨a, rfl⟩ := global_poly_deg1_support ((hP r).1 (vert0 0)) (hPnn r) α hP0
        exact hunit r a
    rw [hfun]; exact isOGRel_symm ((hP r).2.2 s)
  cases b
  · -- b = false: !b = true, matM P = lam * Q, find c with matMtilde c = P
    let c : Fin 4 → k := fun
      | ⟨0, _⟩ => -(P 1 (unitExp 5))
      | ⟨1, _⟩ => P 0 (unitExp 5)
      | ⟨2, _⟩ => -(P 0 (unitExp 4))
      | ⟨3, _⟩ => P 0 (unitExp 3)
    refine ⟨c, hP_eq_of_units c ?_⟩
    -- Extract all 24 linear equations from heval (matM P r (pairExp x y) = lam r * Q)
    have ev : ∀ (r : Fin 4) (x y : Fin 6), matM P r (pairExp x y) =
        (if (x = 0 ∧ y = 5) ∨ (x = 5 ∧ y = 0) then lam r else 0) -
        (if (x = 1 ∧ y = 4) ∨ (x = 4 ∧ y = 1) then lam r else 0) +
        (if (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then lam r else 0) := by
      intro r x y; simpa only [plMat, Bool.not_false, ↓reduceIte] using heval r x y
    have p00 : P 0 (unitExp 0) = 0 := by
      have h := ev 1 0 0; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact neg_eq_zero_k h
    have p01 : P 0 (unitExp 1) = 0 := by
      have h := ev 2 1 1; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact neg_eq_zero_k h
    have p02 : P 0 (unitExp 2) = 0 := by
      have h := ev 3 2 2; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact neg_eq_zero_k h
    have p10 : P 1 (unitExp 0) = 0 := by
      have h := ev 0 0 0; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact h
    have p13 : P 1 (unitExp 3) = 0 := by
      have h := ev 2 3 3; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact neg_eq_zero_k h
    have p14 : P 1 (unitExp 4) = 0 := by
      have h := ev 3 4 4; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact neg_eq_zero_k h
    have p21 : P 2 (unitExp 1) = 0 := by
      have h := ev 0 1 1; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact h
    have p23 : P 2 (unitExp 3) = 0 := by
      have h := ev 1 3 3; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact h
    have p25 : P 2 (unitExp 5) = 0 := by
      have h := ev 3 5 5; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact neg_eq_zero_k h
    have p32 : P 3 (unitExp 2) = 0 := by
      have h := ev 0 2 2; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact h
    have p34 : P 3 (unitExp 4) = 0 := by
      have h := ev 1 4 4; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact h
    have p35 : P 3 (unitExp 5) = 0 := by
      have h := ev 2 5 5; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact h
    have l0_1 : P 1 (unitExp 5) = lam 0 := by
      have h := ev 0 0 5; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    have l0_2 : P 2 (unitExp 4) = -(lam 0) := by
      have h := ev 0 1 4; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact h
    have l0_3 : P 3 (unitExp 3) = lam 0 := by
      have h := ev 0 2 3; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact h
    have l1_0 : -(P 0 (unitExp 5)) = lam 1 := by
      have h := ev 1 0 5; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    have l1_2 : P 2 (unitExp 2) = lam 1 := by
      have h := ev 1 2 3; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact h
    have l1_3 : P 3 (unitExp 1) = -(lam 1) := by
      have h := ev 1 1 4; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact h
    have l2_0 : -(P 0 (unitExp 4)) = -(lam 2) := by
      have h := ev 2 1 4; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    have l2_1 : -(P 1 (unitExp 2)) = lam 2 := by
      have h := ev 2 2 3; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact h
    have l2_3 : P 3 (unitExp 0) = lam 2 := by
      have h := ev 2 0 5; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    have l3_0 : -(P 0 (unitExp 3)) = lam 3 := by
      have h := ev 3 2 3; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    have l3_1 : -(P 1 (unitExp 1)) = -(lam 3) := by
      have h := ev 3 1 4; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    have l3_2 : -(P 2 (unitExp 0)) = lam 3 := by
      have h := ev 3 0 5; simp [matM, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    refine fin4_cases_mk ?_ ?_ ?_ ?_ <;> refine fin6_cases_mk ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp +zetaDelta [plMat, matMtilde, mulP_ite0, sub_zero_k]
    · exact p00.symm
    · exact p01.symm
    · exact p02.symm
    · exact p10.symm
    · rw [l3_0]; exact (neg_inj_k l3_1).symm
    · rw [l2_0, ← l2_1, neg_neg]
    · exact p13.symm
    · exact p14.symm
    · rw [← l3_0] at l3_2; exact (neg_inj_k l3_2).symm
    · exact p21.symm
    · rw [← l1_0] at l1_2; exact l1_2.symm
    · exact p23.symm
    · rw [← l0_1] at l0_2; exact l0_2.symm
    · exact p25.symm
    · rw [neg_inj_k l2_0, l2_3]
    · rw [← l1_0] at l1_3; rw [neg_neg] at l1_3; exact l1_3.symm
    · exact p32.symm
    · rw [← l0_1] at l0_3; exact l0_3.symm
    · exact p34.symm
    · exact p35.symm
  · -- b = true: !b = false, matMtilde P = lam * Q, find c with matM c = P
    let c : Fin 4 → k := fun
      | ⟨0, _⟩ => -(P 1 (unitExp 0))
      | ⟨1, _⟩ => P 0 (unitExp 0)
      | ⟨2, _⟩ => P 0 (unitExp 1)
      | ⟨3, _⟩ => P 0 (unitExp 2)
    refine ⟨c, hP_eq_of_units c ?_⟩
    have ev : ∀ (r : Fin 4) (x y : Fin 6), matMtilde P r (pairExp x y) =
        (if (x = 0 ∧ y = 5) ∨ (x = 5 ∧ y = 0) then lam r else 0) -
        (if (x = 1 ∧ y = 4) ∨ (x = 4 ∧ y = 1) then lam r else 0) +
        (if (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then lam r else 0) := by
      intro r x y; simpa only [plMat, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using heval r x y
    have p03 : P 0 (unitExp 3) = 0 := by
      have h := ev 3 3 3; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact neg_eq_zero_k h
    have p04 : P 0 (unitExp 4) = 0 := by
      have h := ev 2 4 4; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    have p05 : P 0 (unitExp 5) = 0 := by
      have h := ev 1 5 5; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact neg_eq_zero_k h
    have p11 : P 1 (unitExp 1) = 0 := by
      have h := ev 3 1 1; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    have p12 : P 1 (unitExp 2) = 0 := by
      have h := ev 2 2 2; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact neg_eq_zero_k h
    have p15 : P 1 (unitExp 5) = 0 := by
      have h := ev 0 5 5; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    have p20 : P 2 (unitExp 0) = 0 := by
      have h := ev 3 0 0; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact neg_eq_zero_k h
    have p22 : P 2 (unitExp 2) = 0 := by
      have h := ev 1 2 2; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    have p24 : P 2 (unitExp 4) = 0 := by
      have h := ev 0 4 4; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact neg_eq_zero_k h
    have p30 : P 3 (unitExp 0) = 0 := by
      have h := ev 2 0 0; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact h
    have p31 : P 3 (unitExp 1) = 0 := by
      have h := ev 1 1 1; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact neg_eq_zero_k h
    have p33 : P 3 (unitExp 3) = 0 := by
      have h := ev 0 3 3; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact h
    have l0_1 : P 1 (unitExp 0) = lam 0 := by
      have h := ev 0 0 5; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    have l0_2 : -(P 2 (unitExp 1)) = -(lam 0) := by
      have h := ev 0 1 4; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact h
    have l0_3 : P 3 (unitExp 2) = lam 0 := by
      have h := ev 0 2 3; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact h
    have l1_0 : -(P 0 (unitExp 0)) = lam 1 := by
      have h := ev 1 0 5; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    have l1_2 : P 2 (unitExp 3) = lam 1 := by
      have h := ev 1 2 3; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    have l1_3 : -(P 3 (unitExp 4)) = -(lam 1) := by
      have h := ev 1 1 4; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact h
    have l2_0 : P 0 (unitExp 1) = -(lam 2) := by
      have h := ev 2 1 4; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    have l2_1 : -(P 1 (unitExp 3)) = lam 2 := by
      have h := ev 2 2 3; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _)] at h; exact h
    have l2_3 : P 3 (unitExp 5) = lam 2 := by
      have h := ev 2 0 5; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    have l3_0 : -(P 0 (unitExp 2)) = lam 3 := by
      have h := ev 3 2 3; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    have l3_1 : P 1 (unitExp 4) = -(lam 3) := by
      have h := ev 3 1 4; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    have l3_2 : -(P 2 (unitExp 5)) = lam 3 := by
      have h := ev 3 0 5; simp [matMtilde, mulP_lin_at_pair _ _ _ (hPnn _), sub_zero_k] at h; exact h
    refine fin4_cases_mk ?_ ?_ ?_ ?_ <;> refine fin6_cases_mk ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp +zetaDelta [plMat, matM, mulP_ite0, sub_zero_k]
    · exact p03.symm
    · exact p04.symm
    · exact p05.symm
    · exact p11.symm
    · exact p12.symm
    · rw [l2_0, ← l2_1, neg_neg]
    · rw [← l3_0] at l3_1; rw [neg_neg] at l3_1; exact l3_1.symm
    · exact p15.symm
    · exact p20.symm
    · rw [← l0_1] at l0_2; exact (neg_inj_k l0_2).symm
    · exact p22.symm
    · rw [← l1_0] at l1_2; exact l1_2.symm
    · exact p24.symm
    · rw [← l3_0] at l3_2; exact (neg_inj_k l3_2).symm
    · exact p30.symm
    · exact p31.symm
    · rw [← l0_1] at l0_3; exact l0_3.symm
    · exact p33.symm
    · rw [← l1_0] at l1_3; exact (neg_inj_k l1_3).symm
    · rw [l2_0, ← l2_3, neg_neg]

/-- Base Cases 3 & 4: `H^1(pl b 0) = 0` (i.e. `H^1(𝒮(0)) = 0` and `H^1(𝒬(-1)) = 0`). -/
private lemma pl_h1_zero {k : Type} [Field k] [DecidableEq k] (b : Bool) :
    HasCohomDim4 k (plCocycle k b 0 1) (plCoboundary k b 0 1) 0 := by
  rw [hasCohomDim4_iff_hasDim, hasDim_zero_iff]
  intro u hu
  have hdim0 : dimO 1 0 = 0 := rfl
  obtain ⟨v, hvOP, hcv⟩ := og4_zero_of_dimO_zero 1 0 hdim0 (fun s r α => u ((s, r), α))
    ⟨fun s r => (hu.1 s).1 r, hu.2⟩
  have hw_coc : plCocycle k (!b) 1 0 (fun s => plMat b (v s)) :=
    ⟨fun s => ⟨fun r => plMat_isOP5 b (hvOP s) r, fun r => plMat_comp_zero b (hvOP s) r⟩,
     fun s r => by
       have hcd : cechDiff4 (fun s' => plMat b (v s')) s r = plMat b (cechDiff4 v s) r :=
         (funext (plMat_cechDiff4 b v s r)).symm
       rw [hcd]
       exact isOGRel_trans (plMat_isOGRel b (fun r' => isOGRel_symm (hcv s r')) r) ((hu.1 s).2 r)⟩
  obtain ⟨c, hc⟩ := pl_deg1_surj b (fun s => plMat b (v s)) hw_coc
  let v0 : Simplex 0 → Fin 4 → Exp6 → k := fun _ r α => if α = (fun _ => 0) then c r else 0
  have hv0OP : ∀ s r, IsOP5 k 0 s (v0 s r) := fun s r =>
    ⟨⟨[fun _ => 0], fun α hne => by
      by_cases h0 : α = fun _ => 0
      · simp [h0]
      · simp [v0, h0] at hne⟩,
     fun α hne => by
      by_cases h0 : α = fun _ => 0
      · rw [h0]; rfl
      · simp [v0, h0] at hne,
     fun α hne a ha => by
      by_cases h0 : α = fun _ => 0
      · rw [h0] at ha; change (0 : Int) < 0 at ha; omega
      · simp [v0, h0] at hne⟩
  refine ⟨fun s r α => v s r α - v0 s r α,
    fun s => ⟨fun r => isOP5_sub (hvOP s r) (hv0OP s r), fun r => by
      have hsub : plMat b (fun r' α => v s r' α - v0 s r' α) r =
          fun α => plMat b (v s) r α - plMat b (v0 s) r α := funext (plMat_sub b _ _ r)
      rw [hsub]
      obtain ⟨h, hh, he⟩ := isOGRel_symm (hc s r)
      exact ⟨h, hh, fun α => by rw [sub_zero_k]; exact he α⟩⟩,
    fun s r => by
      have hcd : cechDiff4 (fun s' r' α => v s' r' α - v0 s' r' α) s r = cechDiff4 v s r := by
        funext α
        rw [cechDiff4_sub]
        have h0 : cechDiff4 v0 s r α = 0 := by simp only [cechDiff4, v0, altSum, sub_zero_k, sub_self]
        rw [h0, sub_zero_k]
      rw [hcd]; exact hcv s r⟩

/-! ### Full Cohomology of `pl b d`, `𝒮(d)`, and `𝒬(d)` -/

private def dimPl (i : Nat) (d : Int) : Nat :=
  if i = 0 ∧ 0 ≤ d then 4 * binom (d.toNat + 3) 4
  else if i = 4 ∧ d ≤ -3 then 4 * binom ((-d).toNat) 4
  else 0

private lemma pl_h4_vanish_ge_neg2 {k : Type} [Field k] [DecidableEq k]
    (b : Bool) (d : Int) (hd : -2 ≤ d) :
    HasCohomDim4 k (plCocycle k b d 4) (plCoboundary k b d 4) 0 := by
  have hO4 : dimO 4 (d - 1) = 0 := by
    unfold dimO
    have h1 : ¬ (4 = 0 ∧ 0 ≤ d - 1) := by omega
    have h2 : ¬ (4 = 4 ∧ d - 1 ≤ -4) := by omega
    rw [if_neg h1, if_neg h2]
  have h := les_deg4_vanish_of_O4_zero (k := k) (!b) (d - 1) hO4
  simp only [Bool.not_not, show (d - 1) + 1 = d by omega] at h
  exact h

private lemma pl_h3_vanish_ge_neg1 {k : Type} [Field k] [DecidableEq k]
    (b : Bool) (d : Int) (hd : -1 ≤ d) :
    HasCohomDim4 k (plCocycle k b d 3) (plCoboundary k b d 3) 0 := by
  have hO3 : dimO 3 (d - 1) = 0 := by simp [dimO]
  have hO4 : dimO 4 (d - 1) = 0 := by
    unfold dimO
    have h1 : ¬ (4 = 0 ∧ 0 ≤ d - 1) := by omega
    have h2 : ¬ (4 = 4 ∧ d - 1 ≤ -4) := by omega
    rw [if_neg h1, if_neg h2]
  have hiso := les_connecting_iso (k := k) (!b) (d - 1) 3 hO3 hO4 0
  simp only [Bool.not_not, show (d - 1) + 1 = d by omega] at hiso
  exact hiso.mp (pl_h4_vanish_ge_neg2 (!b) (d - 1) (by omega))

private lemma pl_h2_vanish_ge_0 {k : Type} [Field k] [DecidableEq k]
    (b : Bool) (d : Int) (hd : 0 ≤ d) :
    HasCohomDim4 k (plCocycle k b d 2) (plCoboundary k b d 2) 0 := by
  have hO2 : dimO 2 (d - 1) = 0 := by simp [dimO]
  have hO3 : dimO 3 (d - 1) = 0 := by simp [dimO]
  have hiso := les_connecting_iso (k := k) (!b) (d - 1) 2 hO2 hO3 0
  simp only [Bool.not_not, show (d - 1) + 1 = d by omega] at hiso
  exact hiso.mp (pl_h3_vanish_ge_neg1 (!b) (d - 1) (by omega))

private lemma pl_h0_vanish_le_0 {k : Type} [Field k] [DecidableEq k]
    (b : Bool) (d : Int) (hd : d ≤ 0) :
    HasCohomDim4 k (plCocycle k b d 0) (plCoboundary k b d 0) 0 := by
  by_cases hd0 : d = 0
  · subst hd0; exact pl_h0_zero b
  · have hO0 : dimO 0 d = 0 := by
      unfold dimO
      have h1 : ¬ (0 = 0 ∧ 0 ≤ d) := by omega
      have h2 : ¬ (0 = 4 ∧ d ≤ -4) := by omega
      rw [if_neg h1, if_neg h2]
    exact les_deg0_vanish_of_O0_zero b d hO0

private lemma pl_h1_vanish_all {k : Type} [Field k] [DecidableEq k]
    (b : Bool) (d : Int) :
    HasCohomDim4 k (plCocycle k b d 1) (plCoboundary k b d 1) 0 := by
  by_cases hd0 : d = 0
  · subst hd0; exact pl_h1_zero b
  · by_cases hdpos : 0 < d
    · have hO1 : dimO 1 (d - 1) = 0 := by simp [dimO]
      have hO2 : dimO 2 (d - 1) = 0 := by simp [dimO]
      have hiso := les_connecting_iso (k := k) (!b) (d - 1) 1 hO1 hO2 0
      simp only [Bool.not_not, show (d - 1) + 1 = d by omega] at hiso
      exact hiso.mp (pl_h2_vanish_ge_0 (!b) (d - 1) (by omega))
    · have hO0 : dimO 0 d = 0 := by
        unfold dimO
        have h1 : ¬ (0 = 0 ∧ 0 ≤ d) := by omega
        have h2 : ¬ (0 = 4 ∧ d ≤ -4) := by omega
        rw [if_neg h1, if_neg h2]
      have hO1 : dimO 1 d = 0 := by simp [dimO]
      exact (les_connecting_iso (k := k) b d 0 hO0 hO1 0).mpr (pl_h0_vanish_le_0 (!b) (d + 1) (by omega))

private lemma pl_h2_vanish_all {k : Type} [Field k] [DecidableEq k]
    (b : Bool) (d : Int) :
    HasCohomDim4 k (plCocycle k b d 2) (plCoboundary k b d 2) 0 := by
  have hO1 : dimO 1 d = 0 := by simp [dimO]
  have hO2 : dimO 2 d = 0 := by simp [dimO]
  exact (les_connecting_iso (k := k) b d 1 hO1 hO2 0).mpr (pl_h1_vanish_all (!b) (d + 1))

private lemma pl_h3_vanish_all {k : Type} [Field k] [DecidableEq k]
    (b : Bool) (d : Int) :
    HasCohomDim4 k (plCocycle k b d 3) (plCoboundary k b d 3) 0 := by
  have hO2 : dimO 2 d = 0 := by simp [dimO]
  have hO3 : dimO 3 d = 0 := by simp [dimO]
  exact (les_connecting_iso (k := k) b d 2 hO2 hO3 0).mpr (pl_h2_vanish_all (!b) (d + 1))

private lemma pl_h4_vanish_ge_neg3 {k : Type} [Field k] [DecidableEq k]
    (b : Bool) (d : Int) (hd : -3 ≤ d) :
    HasCohomDim4 k (plCocycle k b d 4) (plCoboundary k b d 4) 0 := by
  by_cases hd3 : d = -3
  · subst hd3
    have hO3 : dimO 3 (-3) = 0 := by simp [dimO]
    have hO4 : dimO 4 (-3) = 0 := by simp [dimO]
    exact (les_connecting_iso (k := k) b (-3) 3 hO3 hO4 0).mpr (pl_h3_vanish_all (!b) (-2))
  · exact pl_h4_vanish_ge_neg2 b d (by omega)

private lemma binom_sub_two_pascal (n : Nat) :
    binom (n + 2) 5 - binom n 5 = binom (n + 1) 4 + binom n 4 := by
  have h1 : binom (n + 2) 5 = binom (n + 1) 4 + binom (n + 1) 5 := rfl
  have h2 : binom (n + 1) 5 = binom n 4 + binom n 5 := rfl
  omega

private lemma pl_h0_nonneg {k : Type} [Field k] [DecidableEq k] :
    ∀ (m : Nat) (b : Bool),
      HasCohomDim4 k (plCocycle k b (m : Int) 0) (plCoboundary k b (m : Int) 0) (4 * binom (m + 3) 4)
  | 0, b => by
    have h0 : 4 * binom (0 + 3) 4 = 0 := rfl
    rw [h0]; exact pl_h0_zero b
  | m + 1, b => by
    have hstep := les_deg0_ses (k := k) (!b) (m : Int) (pl_h1_vanish_all (!b) (m : Int)) (pl_h0_nonneg m (!b))
    have hO0 : dimO 0 (m : Int) = binom (m + 4) 4 + binom (m + 3) 4 := by
      simp only [dimO, Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast]
      have h := binom_sub_two_pascal (m + 3)
      rw [show m + 5 = m + 3 + 2 by omega, show m + 4 = m + 3 + 1 by omega]
      exact h
    have harith : 4 * dimO 0 (m : Int) - 4 * binom (m + 3) 4 = 4 * binom (m + 1 + 3) 4 := by
      rw [hO0, show m + 1 + 3 = m + 4 by omega]; omega
    have hres := hstep.2
    simp only [Bool.not_not, harith] at hres
    have hm1 : (m : Int) + 1 = ((m + 1 : Nat) : Int) := by omega
    rwa [hm1] at hres

private lemma pl_h4_le_neg3 {k : Type} [Field k] [DecidableEq k] :
    ∀ (m : Nat) (b : Bool),
      HasCohomDim4 k (plCocycle k b (-((m + 3 : Nat) : Int)) 4)
                     (plCoboundary k b (-((m + 3 : Nat) : Int)) 4) (4 * binom (m + 3) 4)
  | 0, b => by
    have h0 : 4 * binom (0 + 3) 4 = 0 := rfl
    rw [h0]; exact pl_h4_vanish_ge_neg3 b (-3) (by omega)
  | m + 1, b => by
    let d : Int := -((m + 4 : Nat) : Int)
    have hd1 : d + 1 = -((m + 3 : Nat) : Int) := by omega
    have h3 : HasCohomDim4 k (plCocycle k (!b) (d + 1) 3) (plCoboundary k (!b) (d + 1) 3) 0 :=
      pl_h3_vanish_all (!b) (d + 1)
    have h4 : HasCohomDim4 k (plCocycle k (!b) (d + 1) 4) (plCoboundary k (!b) (d + 1) 4) (4 * binom (m + 3) 4) := by
      rw [hd1]; exact pl_h4_le_neg3 m (!b)
    have hstep := les_deg4_ses (k := k) b d h3 h4
    have hO4 : dimO 4 d = binom (m + 4) 4 + binom (m + 3) 4 := by
      unfold dimO
      have h1 : ¬ (4 = 0 ∧ 0 ≤ d) := by omega
      have h2 : 4 = 4 ∧ d ≤ -4 := by omega
      rw [if_neg h1, if_pos h2]
      have ha : (-d + 1).toNat = m + 5 := by omega
      have hb : (-d - 1).toNat = m + 3 := by omega
      rw [ha, hb]
      have h := binom_sub_two_pascal (m + 3)
      rw [show m + 5 = m + 3 + 2 by omega, show m + 4 = m + 3 + 1 by omega]
      exact h
    have harith : 4 * dimO 4 d - 4 * binom (m + 3) 4 = 4 * binom (m + 1 + 3) 4 := by
      rw [hO4, show m + 1 + 3 = m + 4 by omega]; omega
    have hres := hstep.2
    rw [harith] at hres
    exact hres

private theorem cohom_pl {k : Type} [Field k] [DecidableEq k] (b : Bool) (i : Nat) (d : Int) :
    HasCohomDim4 k (plCocycle k b d i) (plCoboundary k b d i) (dimPl i d) := by
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hd0 : 0 ≤ d
    · have hdim : dimPl 0 d = 4 * binom (d.toNat + 3) 4 := by simp [dimPl, hd0]
      rw [hdim]
      have h := pl_h0_nonneg (k := k) d.toNat b
      rwa [show (d.toNat : Int) = d by omega] at h
    · have hdim : dimPl 0 d = 0 := by
        unfold dimPl
        have h1 : ¬ (0 = 0 ∧ 0 ≤ d) := by omega
        have h2 : ¬ (0 = 4 ∧ d ≤ -3) := by omega
        rw [if_neg h1, if_neg h2]
      rw [hdim]; exact pl_h0_vanish_le_0 b d (by omega)
  · by_cases hi1 : i = 1
    · subst hi1; have hdim : dimPl 1 d = 0 := by simp [dimPl]
      rw [hdim]; exact pl_h1_vanish_all b d
    · by_cases hi2 : i = 2
      · subst hi2; have hdim : dimPl 2 d = 0 := by simp [dimPl]
        rw [hdim]; exact pl_h2_vanish_all b d
      · by_cases hi3 : i = 3
        · subst hi3; have hdim : dimPl 3 d = 0 := by simp [dimPl]
          rw [hdim]; exact pl_h3_vanish_all b d
        · by_cases hi4 : i = 4
          · subst hi4
            by_cases hd3 : d ≤ -3
            · have hdim : dimPl 4 d = 4 * binom ((-d).toNat) 4 := by simp [dimPl, hd3]
              rw [hdim]
              let m := (-d - 3).toNat
              have hm_eq : -((m + 3 : Nat) : Int) = d := by omega
              have hm_nat : m + 3 = (-d).toNat := by omega
              have h := pl_h4_le_neg3 (k := k) m b
              rwa [hm_eq, hm_nat] at h
            · have hdim : dimPl 4 d = 0 := by
                unfold dimPl
                have h1 : ¬ (4 = 0 ∧ 0 ≤ d) := by omega
                have h2 : ¬ (4 = 4 ∧ d ≤ -3) := by omega
                rw [if_neg h1, if_neg h2]
              rw [hdim]; exact pl_h4_vanish_ge_neg3 b d (by omega)
          · have hdim : dimPl i d = 0 := by
              unfold dimPl
              have h1 : ¬ (i = 0 ∧ 0 ≤ d) := by omega
              have h2 : ¬ (i = 4 ∧ d ≤ -3) := by omega
              rw [if_neg h1, if_neg h2]
            rw [hdim]; exact les_vanish_ge5 b d i (by omega)

private lemma dimS_eq_dimPl (i : Nat) (d : Int) : dimS i d = dimPl i d := by
  simp only [dimS, dimPl]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hd1 : 1 ≤ d
    · have hd0 : 0 ≤ d := by omega
      simp only [hd1, hd0, and_self, ↓reduceIte]
    · by_cases hd0 : 0 ≤ d
      · have hd_eq : d = 0 := by omega
        subst hd_eq; decide
      · simp only [hd1, hd0, and_false, ↓reduceIte]
        have h04 : ¬ (0 = 4 ∧ d ≤ -4) := by omega
        have h04' : ¬ (0 = 4 ∧ d ≤ -3) := by omega
        simp only [h04, h04', ↓reduceIte]
  · have h1 : ¬ (i = 0 ∧ 1 ≤ d) := by omega
    have h2 : ¬ (i = 0 ∧ 0 ≤ d) := by omega
    simp only [h1, h2, ↓reduceIte]
    by_cases hi4 : i = 4
    · subst hi4
      by_cases hd4 : d ≤ -4
      · have hd3 : d ≤ -3 := by omega
        simp only [hd4, hd3, and_self, ↓reduceIte]
      · by_cases hd3 : d ≤ -3
        · have hd_eq : d = -3 := by omega
          subst hd_eq; decide
        · simp only [hd4, hd3, and_false, ↓reduceIte]
    · have h3 : ¬ (i = 4 ∧ d ≤ -4) := by omega
      have h4 : ¬ (i = 4 ∧ d ≤ -3) := by omega
      simp only [h3, h4, ↓reduceIte]

private lemma dimE_eq_dimPl (i : Nat) (d : Int) : dimE i d = dimPl i (d + 1) := by
  simp only [dimE, dimPl]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hd0 : 0 ≤ d
    · have hd1 : 0 ≤ d + 1 := by omega
      simp only [hd0, hd1, and_self, ↓reduceIte]
      have heq : d.toNat + 4 = (d + 1).toNat + 3 := by omega
      rw [heq]
    · by_cases hd1 : 0 ≤ d + 1
      · have hd_eq : d = -1 := by omega
        subst hd_eq; decide
      · have h04 : ¬ (0 = 4 ∧ d ≤ -5) := by omega
        have h04' : ¬ (0 = 4 ∧ d + 1 ≤ -3) := by omega
        simp only [hd0, hd1, h04, h04', and_false, ↓reduceIte]
  · have h1 : ¬ (i = 0 ∧ 0 ≤ d) := by omega
    have h2 : ¬ (i = 0 ∧ 0 ≤ d + 1) := by omega
    simp only [h1, h2, ↓reduceIte]
    by_cases hi4 : i = 4
    · subst hi4
      by_cases hd5 : d ≤ -5
      · have hd3 : d + 1 ≤ -3 := by omega
        simp only [hd5, hd3, and_self, ↓reduceIte]
        have heq : (-d - 1).toNat = (-(d + 1)).toNat := by omega
        rw [heq]
      · by_cases hd3 : d + 1 ≤ -3
        · have hd_eq : d = -4 := by omega
          subst hd_eq; decide
        · simp only [hd5, hd3, and_false, ↓reduceIte]
    · have h3 : ¬ (i = 4 ∧ d ≤ -5) := by omega
      have h4 : ¬ (i = 4 ∧ d + 1 ≤ -3) := by omega
      simp only [h3, h4, ↓reduceIte]

private theorem cohom_S {k : Type} [Field k] [DecidableEq k] (i : Nat) (d : Int) :
    HasCohomDim4 k (IsSubCocycle k d i) (IsSubCoboundary k d i) (dimS i d) := by
  rw [dimS_eq_dimPl]
  exact cohom_pl true i d

private theorem cohom_E {k : Type} [Field k] [DecidableEq k] (i : Nat) (d : Int) :
    HasCohomDim4 k (IsQuotCocycle k d i) (IsQuotCoboundary k d i) (dimE i d) := by
  rw [dimE_eq_dimPl]
  have h := cohom_pl (k := k) false i (d + 1)
  have hZ : plCocycle k false (d + 1) i = IsQuotCocycle k d i := by
    funext c; apply propext
    simp only [plCocycle, plSec, plMat, Bool.false_eq_true, ↓reduceIte, IsQuotCocycle, IsQuotSec,
      show d + 1 + 1 = d + 2 by omega]
  have hB : plCoboundary k false (d + 1) i = IsQuotCoboundary k d i := by
    funext c; apply propext
    cases i with
    | zero => simp only [plCoboundary, IsQuotCoboundary]
    | succ q =>
      simp only [plCoboundary, plSec, plMat, Bool.false_eq_true, ↓reduceIte, IsQuotCoboundary, IsQuotSec,
        show d + 1 + 1 = d + 2 by omega]
  rwa [hZ, hB] at h

private theorem main_proof :
    ∀ (k : Type) [Field k] [DecidableEq k] (i : Nat) (d : Int),
      HasCohomDim1 k (IsOGCocycle k d i) (IsOGCoboundary k d i) (dimO i d) ∧
      HasCohomDim4 k (IsSubCocycle k d i) (IsSubCoboundary k d i) (dimS i d) ∧
      HasCohomDim4 k (IsQuotCocycle k d i) (IsQuotCoboundary k d i) (dimE i d) :=
  fun _ _ _ i d => ⟨cohom_OG i d, cohom_S i d, cohom_E i d⟩

end OMA.P_mo_381668

theorem OMA.solution : type_of% @OMA.S_mo_381668.main :=
  OMA.P_mo_381668.main_proof
