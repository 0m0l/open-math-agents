import OMAStatements.S_mo_430262

/-!
# Disproof of MathOverflow 430262

Source: https://mathoverflow.net/questions/430262

We prove that no transitive model `N` of first-order `ZF + j + α` (for any ordinal `α`, and in
particular no forcing extension `M[G]` of any countable transitive model of `ZF + j + α`) can
contain `E = {{j(a), j(b)} | a, b ∈ V_{α+1}^N ∧ a ∩ b ≠ ∅}` as a set:

1. Using pure `{∈}`-separation from `V_α^N` with parameter `E` (never invoking `j`), we isolate the
   atom set `A₀ = {j({x}) | x ∈ V_α^N} ∈ N` as the vertices with nonempty inclusion-minimal
   `E`-neighborhoods; for every `b ∈ V_{α+1}^N` and `s ∈ A₀`, `{s, j(b)} ∈ E ↔ ∃ z ∈ b, s = j({z})`.
2. Using pure `{∈}`-replacement on `V_α^N`, `S_succ = {x ∪ {x} | x ∈ V_α^N}` lies in `V_{α+2}^N`,
   so the `ZF + j + α` image axiom supplies `C₀ = j[S_succ] ∈ N`.
3. Internalizing the relativized hierarchy `hSeq = {(γ, V_γ^N) | γ ≤ α} ∈ N`, we reconstruct the
   entire singleton map `g_α = {(x, j({x})) | x ∈ V_α^N} ∈ N` by transfinite recursion along
   `β ≤ α` using only `{∈}`-separation and `{∈}`-replacement with parameters `hSeq, A₀, C₀, E ∈ N`:
   by foundation and transitivity of `V_δ^N`, for each `x ∈ V_{δ+1}^N \ V_δ^N` the unique
   `t ∈ A₀ \ g_δ[V_δ^N]` with `{s ∈ A₀ | {s, u} ∈ E} = g_δ[x] ∪ {t}` for some `u ∈ C₀` is `j({x})`.
4. Pure `{∈}`-separation on `V_α^N` with parameters `g_α, E ∈ N` yields the Cantor-Russell diagonal
   set `D = {x ∈ V_α^N | {g_α(x), x} ∉ E} ∈ V_{α+1}^N`; setting `w = j(D) ∈ V_α^N` gives
   `w ∈ D ↔ {j({w}), j(D)} ∉ E ↔ w ∉ D`, contradiction.
-/

universe u

namespace Mo430262Proof

open OMA.S_mo_430262

/-! ## Section 1: First-order `{∈}`-definability combinators -/

/-- A predicate `P : (Fin n → ZFSet) → Prop` is first-order definable over `M` (with parameters in
`M`, without mentioning `j`). -/
private def IsDef (M : Set ZFSet.{u}) {n : ℕ} (P : (Fin n → ZFSet.{u}) → Prop) : Prop :=
  ∃ (k : ℕ) (φ : SetFormula (n + k)) (params : Fin k → ZFSet.{u}),
    (∀ i : Fin k, params i ∈ M) ∧
    ∀ env : Fin n → ZFSet.{u}, P env ↔ EvalFormula M φ (Fin.append env params)

private theorem fin_cons_append_apply {n k : ℕ} (x : ZFSet.{u})
    (env : Fin n → ZFSet.{u}) (params : Fin k → ZFSet.{u}) (i : Fin (n + 1 + k)) :
    (Fin.cons x (Fin.append env params) : Fin (n + k + 1) → ZFSet.{u}) ⟨i.1, by omega⟩ =
      Fin.append (Fin.cons x env) params i := by
  by_cases h0 : i.1 = 0
  · have hi1 : (⟨i.1, by omega⟩ : Fin (n + k + 1)) = 0 := Fin.ext h0
    have hi2 : i = (0 : Fin (n + 1)).castAdd k := Fin.ext h0
    rw [hi1, hi2, Fin.cons_zero, Fin.append_left, Fin.cons_zero]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hi1 : (⟨i.1, by omega⟩ : Fin (n + k + 1)) = (⟨m, by omega⟩ : Fin (n + k)).succ :=
      Fin.ext hm
    rw [hi1, Fin.cons_succ]
    by_cases hmn : m < n
    · have hl : (⟨m, by omega⟩ : Fin (n + k)) = (⟨m, hmn⟩ : Fin n).castAdd k := Fin.ext rfl
      have hr : i = ((⟨m, hmn⟩ : Fin n).succ).castAdd k := Fin.ext hm
      rw [hl, hr, Fin.append_left, Fin.append_left, Fin.cons_succ]
    · let l : Fin k := ⟨m - n, by omega⟩
      have hl : (⟨m, by omega⟩ : Fin (n + k)) = Fin.natAdd n l := Fin.ext (by dsimp [l]; omega)
      have hr : i = Fin.natAdd (n + 1) l := Fin.ext (by dsimp [l]; omega)
      rw [hl, Fin.append_right, hr, Fin.append_right]

private def reindexFormula {m n : ℕ} : (Fin m → Fin n) → SetFormula m → SetFormula n
  | f, .mem i k => .mem (f i) (f k)
  | f, .eq i k => .eq (f i) (f k)
  | _, .falsum => .falsum
  | f, .imp φ ψ => .imp (reindexFormula f φ) (reindexFormula f ψ)
  | f, .all φ =>
      .all (reindexFormula (Fin.cases 0 (fun i => (f i).succ)) φ)

private theorem eval_reindex (M : Set ZFSet.{u}) {m n : ℕ} (f : Fin m → Fin n)
    (φ : SetFormula m) (env : Fin n → ZFSet.{u}) :
    EvalFormula M (reindexFormula f φ) env ↔ EvalFormula M φ (env ∘ f) := by
  induction φ generalizing n with
  | mem i k => rfl
  | eq i k => rfl
  | falsum => rfl
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ f env) (ihψ f env)
  | all φ ih =>
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    rw [ih]
    have heq : Fin.cons x env ∘ Fin.cases 0 (fun i => (f i).succ) = Fin.cons x (env ∘ f) := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    rw [heq]

private theorem isDef_mem (M : Set ZFSet.{u}) {n : ℕ} (i k : Fin n) :
    IsDef M (fun env : Fin n → ZFSet.{u} => env i ∈ env k) :=
  ⟨0, .mem (i.castAdd 0) (k.castAdd 0), Fin.elim0, fun j => j.elim0, fun env => by
    simp [EvalFormula]⟩

private theorem isDef_eq (M : Set ZFSet.{u}) {n : ℕ} (i k : Fin n) :
    IsDef M (fun env : Fin n → ZFSet.{u} => env i = env k) :=
  ⟨0, .eq (i.castAdd 0) (k.castAdd 0), Fin.elim0, fun j => j.elim0, fun env => by
    simp [EvalFormula]⟩

private theorem isDef_mem_const (M : Set ZFSet.{u}) {n : ℕ} (i : Fin n)
    {c : ZFSet.{u}} (hc : c ∈ M) :
    IsDef M (fun env : Fin n → ZFSet.{u} => env i ∈ c) :=
  ⟨1, .mem (i.castAdd 1) (Fin.natAdd n 0), fun _ => c, fun _ => hc, fun env => by
    simp [EvalFormula, Fin.append_left, Fin.append_right]⟩

private theorem isDef_eq_const (M : Set ZFSet.{u}) {n : ℕ} (i : Fin n)
    {c : ZFSet.{u}} (hc : c ∈ M) :
    IsDef M (fun env : Fin n → ZFSet.{u} => env i = c) :=
  ⟨1, .eq (i.castAdd 1) (Fin.natAdd n 0), fun _ => c, fun _ => hc, fun env => by
    simp [EvalFormula, Fin.append_left, Fin.append_right]⟩

private theorem isDef_falsum (M : Set ZFSet.{u}) {n : ℕ} :
    IsDef M (fun _ : Fin n → ZFSet.{u} => False) :=
  ⟨0, .falsum, Fin.elim0, fun i => i.elim0, fun _ => Iff.rfl⟩

private theorem isDef_imp {M : Set ZFSet.{u}} {n : ℕ}
    {P Q : (Fin n → ZFSet.{u}) → Prop} (hP : IsDef M P) (hQ : IsDef M Q) :
    IsDef M (fun env => P env → Q env) := by
  rcases hP with ⟨k₁, φ, p₁, hp₁, hφ⟩
  rcases hQ with ⟨k₂, ψ, p₂, hp₂, hψ⟩
  let f₁ : Fin (n + k₁) → Fin (n + (k₁ + k₂)) :=
    Fin.addCases (fun i => i.castAdd (k₁ + k₂))
      (fun j => Fin.natAdd n (j.castAdd k₂))
  let f₂ : Fin (n + k₂) → Fin (n + (k₁ + k₂)) :=
    Fin.addCases (fun i => i.castAdd (k₁ + k₂))
      (fun j => Fin.natAdd n (Fin.natAdd k₁ j))
  refine ⟨k₁ + k₂, .imp (reindexFormula f₁ φ) (reindexFormula f₂ ψ),
    Fin.append p₁ p₂, ?_, fun env => ?_⟩
  · intro j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simpa [Fin.append_left] using hp₁ j₁
    · simpa [Fin.append_right] using hp₂ j₂
  · simp only [EvalFormula, eval_reindex]
    have he₁ : Fin.append env (Fin.append p₁ p₂) ∘ f₁ = Fin.append env p₁ := by
      funext j; refine Fin.addCases (fun i => ?_) (fun l => ?_) j
      · simp [f₁, Fin.append_left]
      · simp [f₁, Fin.append_right, Fin.append_left]
    have he₂ : Fin.append env (Fin.append p₁ p₂) ∘ f₂ = Fin.append env p₂ := by
      funext j; refine Fin.addCases (fun i => ?_) (fun l => ?_) j
      · simp [f₂, Fin.append_left]
      · simp [f₂, Fin.append_right]
    rw [he₁, he₂]
    exact imp_congr (hφ env) (hψ env)

private theorem isDef_not {M : Set ZFSet.{u}} {n : ℕ}
    {P : (Fin n → ZFSet.{u}) → Prop} (hP : IsDef M P) :
    IsDef M (fun env => ¬ P env) :=
  isDef_imp hP (isDef_falsum M)

private theorem isDef_or {M : Set ZFSet.{u}} {n : ℕ}
    {P Q : (Fin n → ZFSet.{u}) → Prop} (hP : IsDef M P) (hQ : IsDef M Q) :
    IsDef M (fun env => P env ∨ Q env) := by
  have h := isDef_imp (isDef_not hP) hQ
  rcases h with ⟨k, φ, p, hp, hφ⟩
  refine ⟨k, φ, p, hp, fun env => ?_⟩
  rw [← hφ env]; tauto

private theorem isDef_and {M : Set ZFSet.{u}} {n : ℕ}
    {P Q : (Fin n → ZFSet.{u}) → Prop} (hP : IsDef M P) (hQ : IsDef M Q) :
    IsDef M (fun env => P env ∧ Q env) := by
  have h := isDef_not (isDef_imp hP (isDef_not hQ))
  rcases h with ⟨k, φ, p, hp, hφ⟩
  refine ⟨k, φ, p, hp, fun env => ?_⟩
  rw [← hφ env]; tauto

private theorem isDef_iff {M : Set ZFSet.{u}} {n : ℕ}
    {P Q : (Fin n → ZFSet.{u}) → Prop} (hP : IsDef M P) (hQ : IsDef M Q) :
    IsDef M (fun env => P env ↔ Q env) :=
  let ⟨k, φ, p, hp, hφ⟩ := isDef_and (isDef_imp hP hQ) (isDef_imp hQ hP)
  ⟨k, φ, p, hp, fun env => iff_iff_implies_and_implies.trans (hφ env)⟩

private theorem isDef_all {M : Set ZFSet.{u}} {n : ℕ}
    {P : (Fin (n + 1) → ZFSet.{u}) → Prop} (hP : IsDef M P) :
    IsDef M (fun env : Fin n → ZFSet.{u} => ∀ x ∈ M, P (Fin.cons x env)) := by
  rcases hP with ⟨k, φ, p, hp, hφ⟩
  let f : Fin (n + 1 + k) → Fin (n + k + 1) := fun i => ⟨i.1, by omega⟩
  refine ⟨k, .all (reindexFormula f φ), p, hp, fun env => ?_⟩
  simp only [EvalFormula, eval_reindex]
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  have hcomp : Fin.cons x (Fin.append env p) ∘ f = Fin.append (Fin.cons x env) p :=
    funext fun i => fin_cons_append_apply x env p i
  rw [hcomp]
  exact hφ (Fin.cons x env)

private theorem isDef_ex {M : Set ZFSet.{u}} {n : ℕ}
    {P : (Fin (n + 1) → ZFSet.{u}) → Prop} (hP : IsDef M P) :
    IsDef M (fun env : Fin n → ZFSet.{u} => ∃ x ∈ M, P (Fin.cons x env)) := by
  rcases isDef_not (isDef_all (isDef_not hP)) with ⟨k, φ, p, hp, hφ⟩
  refine ⟨k, φ, p, hp, fun env => ?_⟩
  rw [← hφ env]; push Not; rfl

private theorem isDef_congr {M : Set ZFSet.{u}} {n : ℕ}
    {P Q : (Fin n → ZFSet.{u}) → Prop} (hP : IsDef M P)
    (hPQ : ∀ env : Fin n → ZFSet.{u}, (∀ i, env i ∈ M) → (P env ↔ Q env)) :
    ∃ (k : ℕ) (φ : SetFormula (n + k)) (params : Fin k → ZFSet.{u}),
      (∀ i, params i ∈ M) ∧
      ∀ env : Fin n → ZFSet.{u}, (∀ i, env i ∈ M) →
        (Q env ↔ EvalFormula M φ (Fin.append env params)) := by
  rcases hP with ⟨k, φ, p, hp, hφ⟩
  exact ⟨k, φ, p, hp, fun env henv => (hPQ env henv).symm.trans (hφ env)⟩

/-! ## Section 2: Basic closure properties inside a transitive `ZF`-model -/

private theorem zf_trans {M : Set ZFSet.{u}} (hM : IsZFModel M) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ x) : y ∈ M :=
  hM.1 x hx y hy

private theorem zf_empty {M : Set ZFSet.{u}} (hM : IsZFModel M) : (∅ : ZFSet.{u}) ∈ M :=
  hM.2.1

private theorem zf_pair {M : Set ZFSet.{u}} (hM : IsZFModel M) {a b : ZFSet.{u}}
    (ha : a ∈ M) (hb : b ∈ M) : ({a, b} : ZFSet.{u}) ∈ M :=
  hM.2.2.1 a ha b hb

private theorem zf_singleton {M : Set ZFSet.{u}} (hM : IsZFModel M) {a : ZFSet.{u}}
    (ha : a ∈ M) : ({a} : ZFSet.{u}) ∈ M := by
  have h := zf_pair hM ha ha
  have heq : ({a, a} : ZFSet.{u}) = {a} := ZFSet.ext fun z => by simp
  rwa [heq] at h

private theorem zf_sUnion {M : Set ZFSet.{u}} (hM : IsZFModel M) {x : ZFSet.{u}}
    (hx : x ∈ M) : x.sUnion ∈ M :=
  hM.2.2.2.1 x hx

private theorem zf_union {M : Set ZFSet.{u}} (hM : IsZFModel M) {a b : ZFSet.{u}}
    (ha : a ∈ M) (hb : b ∈ M) : a ∪ b ∈ M := by
  have h := zf_sUnion hM (zf_pair hM ha hb)
  have heq : ({a, b} : ZFSet.{u}).sUnion = a ∪ b := ZFSet.ext fun z => by
    simp
  rwa [heq] at h

private theorem zf_insert {M : Set ZFSet.{u}} (hM : IsZFModel M) {a b : ZFSet.{u}}
    (ha : a ∈ M) (hb : b ∈ M) : insert a b ∈ M := by
  have h := zf_union hM (zf_singleton hM ha) hb
  have heq : ({a} : ZFSet.{u}) ∪ b = insert a b := ZFSet.ext fun z => by simp
  rwa [heq] at h

private theorem zf_kpair {M : Set ZFSet.{u}} (hM : IsZFModel M) {a b : ZFSet.{u}}
    (ha : a ∈ M) (hb : b ∈ M) : kpair a b ∈ M :=
  zf_pair hM (zf_singleton hM ha) (zf_pair hM ha hb)

private theorem zf_relPow {M : Set ZFSet.{u}} (hM : IsZFModel M) {x : ZFSet.{u}}
    (hx : x ∈ M) : relPow M x ∈ M :=
  hM.2.2.2.2.2.1 x hx

private theorem mem_relPow {M : Set ZFSet.{u}} {x y : ZFSet.{u}} :
    y ∈ relPow M x ↔ y ∈ M ∧ y ⊆ x := by
  simp [relPow, and_comm]

private theorem zf_sep {M : Set ZFSet.{u}} (hM : IsZFModel M) {a : ZFSet.{u}} (ha : a ∈ M)
    {Q : ZFSet.{u} → Prop} {P : (Fin 1 → ZFSet.{u}) → Prop} (hP : IsDef M P)
    (hPQ : ∀ z ∈ M, P (fun _ => z) ↔ Q z) :
    ZFSet.sep Q a ∈ M := by
  rcases hP with ⟨k, φ, params, hp, hφ⟩
  let f : Fin (1 + k) → Fin (k + 1) := fun i => ⟨i.1, by omega⟩
  have hmem := hM.2.2.2.2.2.2.1 k (reindexFormula f φ) params hp a ha
  have heq : ZFSet.sep (fun z => EvalFormula M (reindexFormula f φ) (Fin.cons z params)) a =
      ZFSet.sep Q a := by
    refine ZFSet.ext fun z => ?_
    simp only [ZFSet.mem_sep]
    refine and_congr_right fun hza => ?_
    have hzM : z ∈ M := zf_trans hM ha hza
    rw [eval_reindex]
    have hc : Fin.cons z params ∘ f = Fin.append (fun _ : Fin 1 => z) params := by
      funext i
      by_cases h0 : i.1 = 0
      · have h1 : f i = 0 := Fin.ext h0
        have h2 : i = (0 : Fin 1).castAdd k := Fin.ext h0
        change (Fin.cons (α := fun _ => ZFSet.{u}) z params) (f i) = _
        rw [h1, h2, Fin.cons_zero, Fin.append_left]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
        let l : Fin k := ⟨m, by omega⟩
        have h1 : f i = l.succ := Fin.ext hm
        have h2 : i = Fin.natAdd 1 l := Fin.ext (by dsimp [l]; omega)
        change (Fin.cons (α := fun _ => ZFSet.{u}) z params) (f i) = _
        rw [h1, Fin.cons_succ, h2, Fin.append_right]
    have he : (fun _ : Fin 1 => z) = fun _ => z := rfl
    rw [hc, ← hφ, he, hPQ z hzM]
  rwa [heq] at hmem

private theorem zf_repl {M : Set ZFSet.{u}} (hM : IsZFModel M) {a : ZFSet.{u}} (ha : a ∈ M)
    {R : ZFSet.{u} → ZFSet.{u} → Prop} {P : (Fin 2 → ZFSet.{u}) → Prop} (hP : IsDef M P)
    (hPR : ∀ x ∈ M, ∀ y ∈ M, P ![x, y] ↔ R x y)
    (huniq : ∀ x : ZFSet.{u}, x ∈ a → ∀ y₁ ∈ M, ∀ y₂ ∈ M, R x y₁ → R x y₂ → y₁ = y₂) :
    ∃ b ∈ M, ∀ y : ZFSet.{u}, y ∈ b ↔ y ∈ M ∧ ∃ x : ZFSet.{u}, x ∈ a ∧ R x y := by
  rcases hP with ⟨k, φ, params, hp, hφ⟩
  let f : Fin (2 + k) → Fin (k + 2) := fun i => ⟨i.1, by omega⟩
  have hrel : ∀ x ∈ M, ∀ y ∈ M,
      EvalFormula M (reindexFormula f φ) (Fin.cons x (Fin.cons y params)) ↔ R x y := by
    intro x hx y hy
    rw [eval_reindex]
    have hc : Fin.cons x (Fin.cons y params) ∘ f = Fin.append ![x, y] params := by
      funext i
      by_cases h0 : i.1 = 0
      · have h1 : f i = 0 := Fin.ext h0
        have h2 : i = (0 : Fin 2).castAdd k := Fin.ext h0
        change (Fin.cons (α := fun _ => ZFSet.{u}) x
            (Fin.cons (α := fun _ => ZFSet.{u}) y params)) (f i) = _
        rw [h1, h2, Fin.cons_zero, Fin.append_left]; rfl
      · by_cases h1' : i.1 = 1
        · have h1 : f i = (0 : Fin (k + 1)).succ := Fin.ext h1'
          have h2 : i = (1 : Fin 2).castAdd k := Fin.ext h1'
          change (Fin.cons (α := fun _ => ZFSet.{u}) x
            (Fin.cons (α := fun _ => ZFSet.{u}) y params)) (f i) = _
          rw [h1, h2, Fin.cons_succ, Fin.cons_zero, Fin.append_left]; rfl
        · let l : Fin k := ⟨i.1 - 2, by omega⟩
          have h1 : f i = l.succ.succ := Fin.ext (by change i.1 = i.1 - 2 + 1 + 1; omega)
          have h2 : i = Fin.natAdd 2 l := Fin.ext (by dsimp [l]; omega)
          change (Fin.cons (α := fun _ => ZFSet.{u}) x
            (Fin.cons (α := fun _ => ZFSet.{u}) y params)) (f i) = _
          rw [h1, Fin.cons_succ, Fin.cons_succ, h2, Fin.append_right]
    rw [hc, ← hφ, hPR x hx y hy]
  obtain ⟨b, hbM, hb⟩ := hM.2.2.2.2.2.2.2 k (reindexFormula f φ) params hp a ha
    (fun x hxa y₁ hy₁ y₂ hy₂ h1 h2 =>
      huniq x hxa y₁ hy₁ y₂ hy₂
        ((hrel x (zf_trans hM ha hxa) y₁ hy₁).mp h1)
        ((hrel x (zf_trans hM ha hxa) y₂ hy₂).mp h2))
  refine ⟨b, hbM, fun y => ?_⟩
  rw [hb y]
  refine and_congr_right fun hyM => exists_congr fun x => and_congr_right fun hxa => ?_
  exact hrel x (zf_trans hM ha hxa) y hyM

/-! ### Reusable composite first-order `{∈}`-predicates -/

private theorem kpair_inj {a₁ b₁ a₂ b₂ : ZFSet.{u}} (h : kpair a₁ b₁ = kpair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : ({a₁} : ZFSet.{u}) ∈ kpair a₂ b₂ := by
    rw [← h]; simp [kpair]
  have ha : a₁ = a₂ := by
    simp only [kpair, ZFSet.mem_pair] at h1
    rcases h1 with h1 | h1
    · have : a₁ ∈ ({a₂} : ZFSet.{u}) := by rw [← h1]; simp
      simpa using this
    · have : a₂ ∈ ({a₁} : ZFSet.{u}) := by rw [h1]; simp
      exact (by simpa using this : a₂ = a₁).symm
  refine ⟨ha, ?_⟩
  rw [← ha] at h
  have h2 : ({a₁, b₁} : ZFSet.{u}) ∈ kpair a₁ b₂ := by rw [← h]; simp [kpair]
  simp only [kpair, ZFSet.mem_pair] at h2
  rcases h2 with h2 | h2
  · have hb1 : b₁ = a₁ := by
      have : b₁ ∈ ({a₁} : ZFSet.{u}) := by rw [← h2]; simp
      simpa using this
    rw [hb1] at h ⊢
    have h3 : ({a₁, b₂} : ZFSet.{u}) ∈ kpair a₁ a₁ := by rw [h]; simp [kpair]
    simp only [kpair, ZFSet.mem_pair] at h3
    have hm : b₂ ∈ ({a₁, b₂} : ZFSet.{u}) := by simp
    rcases h3 with h3 | h3
    · rw [h3] at hm; exact (ZFSet.mem_singleton.mp hm).symm
    · rw [h3] at hm; exact (by simpa using hm : b₂ = a₁).symm
  · by_cases hba : b₁ = a₁
    · rw [hba] at h2 ⊢
      have hm : b₂ ∈ ({a₁, a₁} : ZFSet.{u}) := by rw [h2]; simp
      exact (by simpa using hm : b₂ = a₁).symm
    · have hm : b₁ ∈ ({a₁, b₂} : ZFSet.{u}) := by rw [← h2]; simp
      exact (ZFSet.mem_pair.mp hm).resolve_left hba

/-- `env p = {env i, env k}` is first-order definable (for `env p, env i, env k ∈ M`). -/
private theorem isDef_isUpair (M : Set ZFSet.{u}) {n : ℕ} (p i k : Fin n) :
    IsDef M (fun env : Fin n → ZFSet.{u} =>
      ∀ z ∈ M, z ∈ env p ↔ z = env i ∨ z = env k) :=
  isDef_all (isDef_iff (isDef_mem M 0 p.succ)
    (isDef_or (isDef_eq M 0 i.succ) (isDef_eq M 0 k.succ)))

private theorem isUpair_iff {M : Set ZFSet.{u}} (hM : IsZFModel M) {p a b : ZFSet.{u}}
    (hp : p ∈ M) (ha : a ∈ M) (hb : b ∈ M) :
    (∀ z ∈ M, z ∈ p ↔ z = a ∨ z = b) ↔ p = ({a, b} : ZFSet.{u}) := by
  constructor
  · intro h
    refine ZFSet.ext fun z => ?_
    rw [ZFSet.mem_pair]
    by_cases hz : z ∈ M
    · exact h z hz
    · constructor
      · intro hzp; exact absurd (zf_trans hM hp hzp) hz
      · rintro (rfl | rfl)
        · exact absurd ha hz
        · exact absurd hb hz
  · rintro rfl z _; exact ZFSet.mem_pair

/-- `{env i, env k} ∈ E` is first-order definable with parameter `E ∈ M`. -/
private def EdgePred (M : Set ZFSet.{u}) (E : ZFSet.{u}) {n : ℕ} (i k : Fin n)
    (env : Fin n → ZFSet.{u}) : Prop :=
  ∃ p ∈ M, (∀ z ∈ M, z ∈ p ↔ z = env i ∨ z = env k) ∧ p ∈ E

private theorem isDef_edge {M : Set ZFSet.{u}} {E : ZFSet.{u}} (hE : E ∈ M)
    {n : ℕ} (i k : Fin n) : IsDef M (EdgePred M E i k) :=
  isDef_ex (isDef_and (isDef_isUpair M 0 i.succ k.succ) (isDef_mem_const M 0 hE))

private theorem edgePred_iff {M : Set ZFSet.{u}} (hM : IsZFModel M) {E : ZFSet.{u}}
    {n : ℕ} (i k : Fin n) (env : Fin n → ZFSet.{u})
    (hi : env i ∈ M) (hk : env k ∈ M) :
    EdgePred M E i k env ↔ ({env i, env k} : ZFSet.{u}) ∈ E := by
  unfold EdgePred
  constructor
  · rintro ⟨p, hp, hup, hpE⟩
    rwa [(isUpair_iff hM hp hi hk).mp hup] at hpE
  · intro h
    exact ⟨{env i, env k}, zf_pair hM hi hk, fun _ _ => ZFSet.mem_pair, h⟩

/-- `env p = kpair (env i) (env k)` is first-order definable. -/
private def IsKpairPred (M : Set ZFSet.{u}) {n : ℕ} (p i k : Fin n)
    (env : Fin n → ZFSet.{u}) : Prop :=
  ∃ s ∈ M, ∃ d ∈ M,
    (∀ z ∈ M, z ∈ s ↔ z = env i ∨ z = env i) ∧
    (∀ z ∈ M, z ∈ d ↔ z = env i ∨ z = env k) ∧
    (∀ z ∈ M, z ∈ env p ↔ z = s ∨ z = d)

private theorem isDef_isKpair (M : Set ZFSet.{u}) {n : ℕ} (p i k : Fin n) :
    IsDef M (IsKpairPred M p i k) :=
  isDef_ex (isDef_ex (isDef_and (isDef_isUpair M 1 i.succ.succ i.succ.succ)
    (isDef_and (isDef_isUpair M 0 i.succ.succ k.succ.succ)
      (isDef_isUpair M p.succ.succ 1 0))))

private theorem isKpairPred_iff {M : Set ZFSet.{u}} (hM : IsZFModel M) {n : ℕ}
    (p i k : Fin n) (env : Fin n → ZFSet.{u})
    (hp : env p ∈ M) (hi : env i ∈ M) (hk : env k ∈ M) :
    IsKpairPred M p i k env ↔ env p = kpair (env i) (env k) := by
  unfold IsKpairPred
  constructor
  · rintro ⟨s, hs, d, hd, h1, h2, h3⟩
    have hs' : s = {env i} := by
      rw [(isUpair_iff hM hs hi hi).mp h1]; exact ZFSet.ext fun z => by simp
    have hd' : d = {env i, env k} := (isUpair_iff hM hd hi hk).mp h2
    have hp' : env p = {s, d} := (isUpair_iff hM hp hs hd).mp h3
    rw [hp', hs', hd']; rfl
  · intro h
    refine ⟨{env i}, zf_singleton hM hi, {env i, env k}, zf_pair hM hi hk,
      fun z _ => by simp, fun z _ => ZFSet.mem_pair, fun z _ => ?_⟩
    rw [h]; exact ZFSet.mem_pair

/-- `kpair (env i) (env k) ∈ env g` (or `∈ c` for a parameter `c ∈ M`) is first-order definable. -/
private def MemKpairVar (M : Set ZFSet.{u}) {n : ℕ} (i k g : Fin n)
    (env : Fin n → ZFSet.{u}) : Prop :=
  ∃ p ∈ M, IsKpairPred M 0 i.succ k.succ (Fin.cons p env) ∧ p ∈ env g

private theorem isDef_memKpairVar (M : Set ZFSet.{u}) {n : ℕ} (i k g : Fin n) :
    IsDef M (MemKpairVar M i k g) :=
  isDef_ex (isDef_and (isDef_isKpair M 0 i.succ k.succ) (isDef_mem M 0 g.succ))

private theorem memKpairVar_iff {M : Set ZFSet.{u}} (hM : IsZFModel M) {n : ℕ}
    (i k g : Fin n) (env : Fin n → ZFSet.{u}) (hi : env i ∈ M) (hk : env k ∈ M) :
    MemKpairVar M i k g env ↔ kpair (env i) (env k) ∈ env g := by
  unfold MemKpairVar
  constructor
  · rintro ⟨p, hp, hkp, hpg⟩
    have heq : p = kpair (env i) (env k) :=
      (isKpairPred_iff hM 0 i.succ k.succ (Fin.cons p env) hp hi hk).mp hkp
    rwa [heq] at hpg
  · intro h
    refine ⟨kpair (env i) (env k), zf_kpair hM hi hk, ?_, h⟩
    exact (isKpairPred_iff hM 0 i.succ k.succ _ (zf_kpair hM hi hk) hi hk).mpr rfl

private def MemKpairConst (M : Set ZFSet.{u}) (c : ZFSet.{u}) {n : ℕ} (i k : Fin n)
    (env : Fin n → ZFSet.{u}) : Prop :=
  ∃ p ∈ M, IsKpairPred M 0 i.succ k.succ (Fin.cons p env) ∧ p ∈ c

private theorem isDef_memKpairConst {M : Set ZFSet.{u}} {c : ZFSet.{u}} (hc : c ∈ M)
    {n : ℕ} (i k : Fin n) : IsDef M (MemKpairConst M c i k) :=
  isDef_ex (isDef_and (isDef_isKpair M 0 i.succ k.succ) (isDef_mem_const M 0 hc))

private theorem memKpairConst_iff {M : Set ZFSet.{u}} (hM : IsZFModel M) {c : ZFSet.{u}}
    {n : ℕ} (i k : Fin n) (env : Fin n → ZFSet.{u}) (hi : env i ∈ M) (hk : env k ∈ M) :
    MemKpairConst M c i k env ↔ kpair (env i) (env k) ∈ c := by
  unfold MemKpairConst
  constructor
  · rintro ⟨p, hp, hkp, hpc⟩
    have heq : p = kpair (env i) (env k) :=
      (isKpairPred_iff hM 0 i.succ k.succ (Fin.cons p env) hp hi hk).mp hkp
    rwa [heq] at hpc
  · intro h
    refine ⟨kpair (env i) (env k), zf_kpair hM hi hk, ?_, h⟩
    exact (isKpairPred_iff hM 0 i.succ k.succ _ (zf_kpair hM hi hk) hi hk).mpr rfl

/-- `env y = ordSucc (env x)` is first-order definable. -/
private def IsSuccPred (M : Set ZFSet.{u}) {n : ℕ} (x y : Fin n)
    (env : Fin n → ZFSet.{u}) : Prop :=
  ∀ z ∈ M, z ∈ env y ↔ z = env x ∨ z ∈ env x

private theorem isDef_isSucc (M : Set ZFSet.{u}) {n : ℕ} (x y : Fin n) :
    IsDef M (IsSuccPred M x y) :=
  isDef_all (isDef_iff (isDef_mem M 0 y.succ)
    (isDef_or (isDef_eq M 0 x.succ) (isDef_mem M 0 x.succ)))

private theorem isSuccPred_iff {M : Set ZFSet.{u}} (hM : IsZFModel M) {n : ℕ}
    (x y : Fin n) (env : Fin n → ZFSet.{u}) (hx : env x ∈ M) (hy : env y ∈ M) :
    IsSuccPred M x y env ↔ env y = ordSucc (env x) := by
  unfold IsSuccPred ordSucc
  constructor
  · intro h
    refine ZFSet.ext fun z => ?_
    rw [ZFSet.mem_insert_iff]
    by_cases hz : z ∈ M
    · exact h z hz
    · constructor
      · intro hzy; exact absurd (zf_trans hM hy hzy) hz
      · rintro (rfl | hzx)
        · exact absurd hx hz
        · exact absurd (zf_trans hM hx hzx) hz
  · intro h z _; rw [h, ZFSet.mem_insert_iff]

/-- Cartesian product `a × b` of Kuratowski pairs lies in `M`. -/
private theorem zf_kprod {M : Set ZFSet.{u}} (hM : IsZFModel M) {a b : ZFSet.{u}}
    (ha : a ∈ M) (hb : b ∈ M) :
    ∃ prod ∈ M, ∀ p : ZFSet.{u}, p ∈ prod ↔
      ∃ x : ZFSet.{u}, x ∈ a ∧ ∃ y : ZFSet.{u}, y ∈ b ∧ p = kpair x y := by
  have hfiber : ∀ x ∈ a, ∃ fx ∈ M, ∀ p : ZFSet.{u}, p ∈ fx ↔
      ∃ y : ZFSet.{u}, y ∈ b ∧ p = kpair x y := by
    intro x hxa
    have hxM : x ∈ M := zf_trans hM ha hxa
    let P : (Fin 2 → ZFSet.{u}) → Prop := fun env =>
      ∃ c ∈ M, c = x ∧ IsKpairPred M 2 0 1 (Fin.cons c env)
    have hP : IsDef M P :=
      isDef_ex (isDef_and (isDef_eq_const M 0 hxM) (isDef_isKpair M 2 0 1))
    obtain ⟨fx, hfxM, hfx⟩ := zf_repl hM hb (R := fun y p => p = kpair x y) hP
      (fun y hy p hp => by
        simp only [P]
        constructor
        · rintro ⟨c, hc, rfl, hkp⟩
          exact (isKpairPred_iff hM 2 0 1 (Fin.cons c ![y, p]) hp hc hy).mp hkp
        · intro h
          exact ⟨x, hxM, rfl,
            (isKpairPred_iff hM 2 0 1 (Fin.cons x ![y, p]) hp hxM hy).mpr h⟩)
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2.symm)
    refine ⟨fx, hfxM, fun p => ?_⟩
    rw [hfx p]
    constructor
    · rintro ⟨_, y, hyb, rfl⟩; exact ⟨y, hyb, rfl⟩
    · rintro ⟨y, hyb, rfl⟩
      exact ⟨zf_kpair hM hxM (zf_trans hM hb hyb), y, hyb, rfl⟩
  let Q : (Fin 2 → ZFSet.{u}) → Prop := fun env =>
    ∀ p ∈ M, p ∈ env 1 ↔ ∃ y ∈ M, y ∈ b ∧ IsKpairPred M 1 2 0 (Fin.cons y (Fin.cons p env))
  have hQ : IsDef M Q :=
    isDef_all (isDef_iff (isDef_mem M 0 2)
      (isDef_ex (isDef_and (isDef_mem_const M 0 hb) (isDef_isKpair M 1 2 0))))
  have hQR : ∀ x ∈ M, ∀ fx ∈ M, Q ![x, fx] ↔
      (∀ p : ZFSet.{u}, p ∈ fx ↔ ∃ y : ZFSet.{u}, y ∈ b ∧ p = kpair x y) := by
    intro x hx fx hfx
    simp only [Q]
    constructor
    · intro h p
      by_cases hp : p ∈ M
      · have hphp : p ∈ fx ↔ _ := h p hp
        rw [hphp]
        constructor
        · rintro ⟨y, hyM, hyb, hkp⟩
          refine ⟨y, hyb, ?_⟩
          exact (isKpairPred_iff hM 1 2 0 (Fin.cons y (Fin.cons p ![x, fx])) hp hx hyM).mp hkp
        · rintro ⟨y, hyb, hkp⟩
          have hyM := zf_trans hM hb hyb
          refine ⟨y, hyM, hyb, ?_⟩
          exact (isKpairPred_iff hM 1 2 0 (Fin.cons y (Fin.cons p ![x, fx])) hp hx hyM).mpr hkp
      · constructor
        · intro hpf; exact absurd (zf_trans hM hfx hpf) hp
        · rintro ⟨y, hyb, rfl⟩; exact absurd (zf_kpair hM hx (zf_trans hM hb hyb)) hp
    · intro h p hp
      change p ∈ fx ↔ _
      rw [h p]
      constructor
      · rintro ⟨y, hyb, hkp⟩
        have hyM := zf_trans hM hb hyb
        exact ⟨y, hyM, hyb,
          (isKpairPred_iff hM 1 2 0 (Fin.cons y (Fin.cons p ![x, fx])) hp hx hyM).mpr hkp⟩
      · rintro ⟨y, hyM, hyb, hkp⟩
        exact ⟨y, hyb,
          (isKpairPred_iff hM 1 2 0 (Fin.cons y (Fin.cons p ![x, fx])) hp hx hyM).mp hkp⟩
  obtain ⟨fam, hfamM, hfam⟩ := zf_repl hM ha hQ hQR
    (fun _ _ fx₁ _ fx₂ _ h1 h2 => ZFSet.ext fun p => (h1 p).trans (h2 p).symm)
  refine ⟨fam.sUnion, zf_sUnion hM hfamM, fun p => ?_⟩
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨fx, hfxF, hpf⟩
    rcases (hfam fx).mp hfxF with ⟨_, x, hxa, hfx⟩
    rcases (hfx p).mp hpf with ⟨y, hyb, rfl⟩
    exact ⟨x, hxa, y, hyb, rfl⟩
  · rintro ⟨x, hxa, y, hyb, rfl⟩
    rcases hfiber x hxa with ⟨fx, hfxM, hfx⟩
    exact ⟨fx, (hfam fx).mpr ⟨hfxM, x, hxa, hfx⟩, (hfx _).mpr ⟨y, hyb, rfl⟩⟩

/-! ## Section 3: Von Neumann ordinals and relativized cumulative hierarchy -/

private theorem zf_not_mem_self (x : ZFSet.{u}) : x ∉ x :=
  Acc.rec (motive := fun z _ => z ∉ z) (fun z _ ih hz => ih z hz hz) (ZFSet.mem_wf.apply x)

private theorem zf_not_mem_cycle {x y : ZFSet.{u}} (hxy : x ∈ y) (hyx : y ∈ x) : False :=
  Acc.rec (motive := fun z _ => ∀ w : ZFSet.{u}, z ∈ w → w ∈ z → False)
    (fun z _ ih w hzw hwz => ih w hwz z hwz hzw)
    (ZFSet.mem_wf.apply x) y hxy hyx

private theorem isOrdinal_of_mem {α β : ZFSet.{u}} (hα : IsOrdinal α) (hβ : β ∈ α) :
    IsOrdinal β :=
  ⟨hα.2 β hβ, fun γ hγ => hα.2 γ (hα.1 β hβ γ hγ)⟩

private theorem isOrdinal_succ {α : ZFSet.{u}} (hα : IsOrdinal α) :
    IsOrdinal (ordSucc α) := by
  refine ⟨fun y hy z hz => ?_, fun y hy => ?_⟩
  · simp only [ordSucc, ZFSet.mem_insert_iff] at hy ⊢
    rcases hy with rfl | hy
    · exact Or.inr hz
    · exact Or.inr (hα.1 y hy z hz)
  · simp only [ordSucc, ZFSet.mem_insert_iff] at hy
    rcases hy with rfl | hy
    · exact hα.1
    · exact hα.2 y hy

private theorem ord_trichotomy (α : ZFSet.{u}) :
    IsOrdinal α → ∀ β : ZFSet.{u}, IsOrdinal β → α ∈ β ∨ α = β ∨ β ∈ α := by
  refine ZFSet.mem_wf.induction (C := fun α =>
    IsOrdinal α → ∀ β : ZFSet.{u}, IsOrdinal β → α ∈ β ∨ α = β ∨ β ∈ α) α fun α ihα hα β => ?_
  refine ZFSet.mem_wf.induction (C := fun β =>
    IsOrdinal β → α ∈ β ∨ α = β ∨ β ∈ α) β fun β ihβ hβ => ?_
  by_cases h1 : ∃ γ : ZFSet.{u}, γ ∈ α ∧ ¬ γ ∈ β
  · rcases h1 with ⟨γ, hγα, hγβ⟩
    rcases ihα γ hγα (isOrdinal_of_mem hα hγα) β hβ with h | rfl | h
    · exact absurd h hγβ
    · exact Or.inr (Or.inr hγα)
    · exact Or.inr (Or.inr (hα.1 γ hγα β h))
  · by_cases h2 : ∃ δ : ZFSet.{u}, δ ∈ β ∧ ¬ δ ∈ α
    · rcases h2 with ⟨δ, hδβ, hδα⟩
      rcases ihβ δ hδβ (isOrdinal_of_mem hβ hδβ) with h | rfl | h
      · exact Or.inl (hβ.1 δ hδβ α h)
      · exact Or.inl hδβ
      · exact absurd h hδα
    · push Not at h1 h2
      exact Or.inr (Or.inl (ZFSet.ext fun z => ⟨h1 z, h2 z⟩))

private theorem ord_cases {γ : ZFSet.{u}} (hγ : IsOrdinal γ) :
    γ = ∅ ∨ (∃ δ : ZFSet.{u}, δ ∈ γ ∧ γ = ordSucc δ) ∨ IsLimitOrdinal γ := by
  by_cases h0 : γ = ∅
  · exact Or.inl h0
  · by_cases hs : ∃ δ : ZFSet.{u}, δ ∈ γ ∧ γ = ordSucc δ
    · exact Or.inr (Or.inl hs)
    · refine Or.inr (Or.inr ⟨hγ, h0, fun δ hδ => ?_⟩)
      push Not at hs
      have hδo : IsOrdinal (ordSucc δ) := isOrdinal_succ (isOrdinal_of_mem hγ hδ)
      rcases ord_trichotomy (ordSucc δ) hδo γ hγ with h | heq | h
      · exact h
      · exact absurd heq.symm (hs δ hδ)
      · simp only [ordSucc, ZFSet.mem_insert_iff] at h
        rcases h with heq | h
        · exact absurd (heq ▸ hδ) (zf_not_mem_self _)
        · exact (zf_not_mem_cycle hδ h).elim

private theorem ordSucc_inj {δ₁ δ₂ : ZFSet.{u}} (h : ordSucc δ₁ = ordSucc δ₂) : δ₁ = δ₂ := by
  by_contra hne
  have h1 : δ₁ ∈ ordSucc δ₂ := by rw [← h]; simp [ordSucc]
  have h2 : δ₂ ∈ ordSucc δ₁ := by rw [h]; simp [ordSucc]
  simp only [ordSucc, ZFSet.mem_insert_iff] at h1 h2
  exact zf_not_mem_cycle (h1.resolve_left hne) (h2.resolve_left (Ne.symm hne))

private theorem not_limit_succ (δ : ZFSet.{u}) : ¬ IsLimitOrdinal (ordSucc δ) := by
  intro hl
  have h := hl.2.2 δ (by simp [ordSucc])
  simp only [ordSucc, ZFSet.mem_insert_iff] at h
  rcases h with heq | hmem
  · have : insert δ δ ∈ insert δ δ := by
      conv_lhs => rw [← heq]
      exact ZFSet.mem_insert_iff.mpr (Or.inl rfl)
    exact zf_not_mem_self _ this
  · have : δ ∈ insert δ δ := by simp
    exact zf_not_mem_cycle this hmem

private theorem mem_alpha_of_succ_le {α γ δ : ZFSet.{u}} (hα : IsOrdinal α)
    (hγ : γ ∈ ordSucc α) (hδ : δ ∈ γ) : δ ∈ α := by
  simp only [ordSucc, ZFSet.mem_insert_iff] at hγ
  rcases hγ with rfl | hγα
  · exact hδ
  · exact hα.1 γ hγα δ hδ

private theorem relHierarchy_unique {M : Set ZFSet.{u}} {α : ZFSet.{u}} (hα : IsOrdinal α)
    {V₁ V₂ : ZFSet.{u} → ZFSet.{u}} (h₁ : IsRelHierarchy M α V₁) (h₂ : IsRelHierarchy M α V₂) :
    ∀ γ : ZFSet.{u}, γ ∈ ordSucc α → V₁ γ = V₂ γ := by
  have hαs : IsOrdinal (ordSucc α) := isOrdinal_succ hα
  intro γ
  refine ZFSet.mem_wf.induction
    (C := fun γ => γ ∈ ordSucc α → V₁ γ = V₂ γ)
    γ fun γ ih hγ => ?_
  rcases ord_cases (isOrdinal_of_mem hαs hγ) with rfl | ⟨δ, hδγ, hγeq⟩ | hlim
  · rw [h₁.2.1, h₂.2.1]
  · have hδα : δ ∈ α := mem_alpha_of_succ_le hα hγ hδγ
    have hδs : δ ∈ ordSucc α := by simp [ordSucc, hδα]
    rw [hγeq, h₁.2.2.1 δ hδα, h₂.2.2.1 δ hδα, ih δ hδγ hδs]
  · refine ZFSet.ext fun z => ?_
    rw [h₁.2.2.2 γ hγ hlim z, h₂.2.2.2 γ hγ hlim z]
    refine exists_congr fun δ => and_congr_right fun hδγ => ?_
    rw [ih δ hδγ (hαs.1 γ hγ δ hδγ)]

private theorem relHierarchy_trans {M : Set ZFSet.{u}} (hM : IsZFModel M) {α : ZFSet.{u}}
    (hα : IsOrdinal α) {V : ZFSet.{u} → ZFSet.{u}} (hV : IsRelHierarchy M α V) :
    ∀ γ : ZFSet.{u}, γ ∈ ordSucc α → IsTransitiveElem (V γ) := by
  have hαs : IsOrdinal (ordSucc α) := isOrdinal_succ hα
  intro γ
  refine ZFSet.mem_wf.induction
    (C := fun γ => γ ∈ ordSucc α → IsTransitiveElem (V γ))
    γ fun γ ih hγ => ?_
  rcases ord_cases (isOrdinal_of_mem hαs hγ) with rfl | ⟨δ, hδγ, hγeq⟩ | hlim
  · rw [hV.2.1]; intro y hy; exact (ZFSet.notMem_empty y hy).elim
  · have hδα : δ ∈ α := mem_alpha_of_succ_le hα hγ hδγ
    have hδs : δ ∈ ordSucc α := by simp [ordSucc, hδα]
    rw [hγeq, hV.2.2.1 δ hδα]
    intro y hy z hzy
    rcases mem_relPow.mp hy with ⟨hyM, hysub⟩
    have hzδ : z ∈ V δ := hysub hzy
    exact mem_relPow.mpr ⟨zf_trans hM hyM hzy, fun w hwz => ih δ hδγ hδs z hzδ w hwz⟩
  · intro y hy z hzy
    rcases (hV.2.2.2 γ hγ hlim y).mp hy with ⟨δ, hδγ, hyδ⟩
    exact (hV.2.2.2 γ hγ hlim z).mpr ⟨δ, hδγ, ih δ hδγ (hαs.1 γ hγ δ hδγ) y hyδ z hzy⟩

private theorem relHierarchy_mono {M : Set ZFSet.{u}} (hM : IsZFModel M) {α : ZFSet.{u}}
    (hα : IsOrdinal α) {V : ZFSet.{u} → ZFSet.{u}} (hV : IsRelHierarchy M α V) :
    ∀ γ : ZFSet.{u}, γ ∈ ordSucc α → ∀ δ : ZFSet.{u}, δ ∈ γ → V δ ⊆ V γ := by
  have hαs : IsOrdinal (ordSucc α) := isOrdinal_succ hα
  intro γ
  refine ZFSet.mem_wf.induction
    (C := fun γ => γ ∈ ordSucc α → ∀ δ, δ ∈ γ → V δ ⊆ V γ)
    γ fun γ ih hγ δ hδγ => ?_
  rcases ord_cases (isOrdinal_of_mem hαs hγ) with rfl | ⟨η, hηγ, hγeq⟩ | hlim
  · exact (ZFSet.notMem_empty δ hδγ).elim
  · have hηα : η ∈ α := mem_alpha_of_succ_le hα hγ hηγ
    have hηs : η ∈ ordSucc α := by simp [ordSucc, hηα]
    have hsub_self : V η ⊆ V γ := by
      rw [hγeq, hV.2.2.1 η hηα]
      intro z hz
      exact mem_relPow.mpr ⟨zf_trans hM (hV.1 η hηs) hz,
        fun w hw => relHierarchy_trans hM hα hV η hηs z hz w hw⟩
    rw [hγeq] at hδγ
    simp only [ordSucc, ZFSet.mem_insert_iff] at hδγ
    rcases hδγ with rfl | hδη
    · exact hsub_self
    · exact (ih η hηγ hηs δ hδη).trans hsub_self
  · intro z hz
    exact (hV.2.2.2 γ hγ hlim z).mpr ⟨δ, hδγ, hz⟩

private theorem relHierarchy_rank {M : Set ZFSet.{u}} {α : ZFSet.{u}} (hα : IsOrdinal α)
    {V : ZFSet.{u} → ZFSet.{u}} (hV : IsRelHierarchy M α V) :
    ∀ γ : ZFSet.{u}, γ ∈ ordSucc α → ∀ x : ZFSet.{u}, x ∈ V γ →
      ∃ δ : ZFSet.{u}, δ ∈ γ ∧ x ∈ V (ordSucc δ) ∧ x ∉ V δ := by
  have hαs : IsOrdinal (ordSucc α) := isOrdinal_succ hα
  intro γ
  refine ZFSet.mem_wf.induction
    (C := fun γ => γ ∈ ordSucc α →
      ∀ x, x ∈ V γ → ∃ δ, δ ∈ γ ∧ x ∈ V (ordSucc δ) ∧ x ∉ V δ)
    γ fun γ ih hγ x hx => ?_
  rcases ord_cases (isOrdinal_of_mem hαs hγ) with rfl | ⟨η, hηγ, hγeq⟩ | hlim
  · rw [hV.2.1] at hx; exact (ZFSet.notMem_empty x hx).elim
  · have hηs : η ∈ ordSucc α := hαs.1 γ hγ η hηγ
    by_cases hxη : x ∈ V η
    · rcases ih η hηγ hηs x hxη with ⟨δ, hδη, h1, h2⟩
      exact ⟨δ, (isOrdinal_of_mem hαs hγ).1 η hηγ δ hδη, h1, h2⟩
    · exact ⟨η, hηγ, hγeq ▸ hx, hxη⟩
  · rcases (hV.2.2.2 γ hγ hlim x).mp hx with ⟨η, hηγ, hxη⟩
    rcases ih η hηγ (hαs.1 γ hγ η hηγ) x hxη with ⟨δ, hδη, h1, h2⟩
    exact ⟨δ, (isOrdinal_of_mem hαs hγ).1 η hηγ δ hδη, h1, h2⟩

/-! ### Internalization of the hierarchy function `h = {(γ, V γ) | γ ≤ α}` in `M` -/

/-- First-order `{∈}`-formula `HierSeqPred M ![β, h]` characterizing `{(γ, V γ) | γ ≤ β}`. -/
private def HierSeqPred (M : Set ZFSet.{u}) (env : Fin 2 → ZFSet.{u}) : Prop :=
  (∀ p ∈ M, p ∈ env 1 →
    ∃ γ ∈ M, ∃ v ∈ M, (γ = env 0 ∨ γ ∈ env 0) ∧
      IsKpairPred M 2 1 0 (Fin.cons v (Fin.cons γ (Fin.cons p env)))) ∧
  (∀ γ ∈ M, (γ = env 0 ∨ γ ∈ env 0) →
    ∃ v ∈ M, MemKpairVar M 1 0 3 (Fin.cons v (Fin.cons γ env)) ∧
      ∀ v' ∈ M, MemKpairVar M 2 0 4 (Fin.cons v' (Fin.cons v (Fin.cons γ env))) → v' = v) ∧
  (∀ γ ∈ M, ∀ v ∈ M, (γ = env 0 ∨ γ ∈ env 0) →
    MemKpairVar M 1 0 3 (Fin.cons v (Fin.cons γ env)) →
    ((¬ ∃ z ∈ M, z ∈ γ) → ¬ ∃ z ∈ M, z ∈ v) ∧
    (∀ δ ∈ M, δ ∈ γ → IsSuccPred M 0 2 (Fin.cons δ (Fin.cons v (Fin.cons γ env))) →
      ∀ vd ∈ M, MemKpairVar M 1 0 5 (Fin.cons vd (Fin.cons δ (Fin.cons v (Fin.cons γ env)))) →
        ∀ y ∈ M, y ∈ v ↔ ∀ z ∈ M, z ∈ y → z ∈ vd) ∧
    ((∃ z ∈ M, z ∈ γ) →
      (¬ ∃ δ ∈ M, δ ∈ γ ∧ IsSuccPred M 0 2 (Fin.cons δ (Fin.cons v (Fin.cons γ env)))) →
      ∀ y ∈ M, y ∈ v ↔
        ∃ δ ∈ M, δ ∈ γ ∧ ∃ vd ∈ M,
          MemKpairVar M 1 0 6
            (Fin.cons vd (Fin.cons δ (Fin.cons y (Fin.cons v (Fin.cons γ env))))) ∧ y ∈ vd))

private theorem isDef_hierSeqPred (M : Set ZFSet.{u}) : IsDef M (HierSeqPred M) := by
  unfold HierSeqPred
  refine isDef_and ?_ (isDef_and ?_ ?_)
  · exact isDef_all (isDef_imp (isDef_mem M 0 2)
      (isDef_ex (isDef_ex (isDef_and
        (isDef_or (isDef_eq M 1 3) (isDef_mem M 1 3))
        (isDef_isKpair M 2 1 0)))))
  · exact isDef_all (isDef_imp (isDef_or (isDef_eq M 0 1) (isDef_mem M 0 1))
      (isDef_ex (isDef_and (isDef_memKpairVar M 1 0 3)
        (isDef_all (isDef_imp (isDef_memKpairVar M 2 0 4) (isDef_eq M 0 1))))))
  · have hc1 := isDef_imp (n := 4) (isDef_not (isDef_ex (isDef_mem M 0 2)))
      (isDef_not (isDef_ex (isDef_mem M 0 1)))
    have hc2 := isDef_all (n := 4) (isDef_imp (isDef_mem M 0 2)
      (isDef_imp (isDef_isSucc M 0 2)
        (isDef_all (isDef_imp (isDef_memKpairVar M 1 0 5)
          (isDef_all (isDef_iff (isDef_mem M 0 3)
            (isDef_all (isDef_imp (isDef_mem M 0 1) (isDef_mem M 0 2)))))))))
    have hc3 := isDef_imp (n := 4) (isDef_ex (isDef_mem M 0 2))
      (isDef_imp (isDef_not (isDef_ex (isDef_and (isDef_mem M 0 2) (isDef_isSucc M 0 2))))
        (isDef_all (isDef_iff (isDef_mem M 0 1)
          (isDef_ex (isDef_and (isDef_mem M 0 3)
            (isDef_ex (isDef_and (isDef_memKpairVar M 1 0 6) (isDef_mem M 2 0))))))))
    exact isDef_all (isDef_all (isDef_imp
      (isDef_or (isDef_eq M 1 2) (isDef_mem M 1 2))
      (isDef_imp (isDef_memKpairVar M 1 0 3)
        (isDef_and hc1 (isDef_and hc2 hc3)))))

private def IsExactHierSeq (V : ZFSet.{u} → ZFSet.{u}) (β h : ZFSet.{u}) : Prop :=
  ∀ p : ZFSet.{u}, p ∈ h ↔ ∃ γ : ZFSet.{u}, γ ∈ ordSucc β ∧ p = kpair γ (V γ)

private theorem hierSeqPred_iff_exact {M : Set ZFSet.{u}} (hM : IsZFModel M) {α : ZFSet.{u}}
    (hα : IsOrdinal α) {V : ZFSet.{u} → ZFSet.{u}} (hV : IsRelHierarchy M α V)
    {β h : ZFSet.{u}} (hβs : β ∈ ordSucc α) (hβM : β ∈ M) (hhM : h ∈ M) :
    HierSeqPred M ![β, h] ↔ IsExactHierSeq V β h := by
  have hαs : IsOrdinal (ordSucc α) := isOrdinal_succ hα
  have hβo : IsOrdinal β := isOrdinal_of_mem hαs hβs
  have hle_α : ∀ γ : ZFSet.{u}, γ ∈ ordSucc β → γ ∈ ordSucc α := fun γ hγ => by
    simp only [ordSucc, ZFSet.mem_insert_iff] at hγ
    rcases hγ with rfl | hγβ
    · exact hβs
    · exact hαs.1 β hβs γ hγβ
  constructor
  · rintro ⟨hdom, hfun, hrec⟩
    have hval : ∀ γ : ZFSet.{u}, γ ∈ ordSucc β → ∀ v ∈ M, kpair γ v ∈ h → v = V γ := by
      intro γ
      refine ZFSet.mem_wf.induction
        (C := fun γ => γ ∈ ordSucc β → ∀ v ∈ M, kpair γ v ∈ h → v = V γ)
        γ fun γ ih hγβ v hvM hkv => ?_
      have hγM : γ ∈ M := by
        simp only [ordSucc, ZFSet.mem_insert_iff] at hγβ
        rcases hγβ with rfl | h1
        · exact hβM
        · exact zf_trans hM hβM h1
      have hγor : γ = β ∨ γ ∈ β := by simpa [ordSucc] using hγβ
      have hkv' : MemKpairVar M 1 0 3 (Fin.cons v (Fin.cons γ ![β, h])) :=
        (memKpairVar_iff hM 1 0 3 (Fin.cons v (Fin.cons γ ![β, h])) hγM hvM).mpr hkv
      rcases hrec γ hγM v hvM hγor hkv' with ⟨h0, hsucc, hlim⟩
      have hγα : γ ∈ ordSucc α := hle_α γ hγβ
      rcases ord_cases (isOrdinal_of_mem hαs hγα) with rfl | ⟨δ, hδγ, hγeq⟩ | hγlim
      · rw [hV.2.1]
        have hempty := h0 (by rintro ⟨z, _, hz⟩; exact ZFSet.notMem_empty z hz)
        refine ZFSet.ext fun z => ⟨fun hzv => ?_, fun hz => (ZFSet.notMem_empty z hz).elim⟩
        exact (hempty ⟨z, zf_trans hM hvM hzv, hzv⟩).elim
      · have hδβ : δ ∈ ordSucc β := (isOrdinal_succ hβo).1 γ hγβ δ hδγ
        have hδM : δ ∈ M := zf_trans hM hγM hδγ
        have hδor : δ = β ∨ δ ∈ β := by simpa [ordSucc] using hδβ
        rcases hfun δ hδM hδor with ⟨vd, hvdM, hkvd', _⟩
        have hkvd : kpair δ vd ∈ h :=
          (memKpairVar_iff hM 1 0 3 (Fin.cons vd (Fin.cons δ ![β, h])) hδM hvdM).mp hkvd'
        have hvd_eq : vd = V δ := ih δ hδγ hδβ vd hvdM hkvd
        have hsp : IsSuccPred M 0 2 (Fin.cons δ (Fin.cons v (Fin.cons γ ![β, h]))) :=
          (isSuccPred_iff hM 0 2 (Fin.cons δ (Fin.cons v (Fin.cons γ ![β, h]))) hδM hγM).mpr hγeq
        have hkvd2 : MemKpairVar M 1 0 5
            (Fin.cons vd (Fin.cons δ (Fin.cons v (Fin.cons γ ![β, h])))) :=
          (memKpairVar_iff hM 1 0 5 _ hδM hvdM).mpr hkvd
        have hiff := hsucc δ hδM hδγ hsp vd hvdM hkvd2
        have hδα : δ ∈ α := mem_alpha_of_succ_le hα hγα hδγ
        rw [hγeq, hV.2.2.1 δ hδα]
        refine ZFSet.ext fun y => ?_
        rw [mem_relPow]
        by_cases hyM : y ∈ M
        · rw [hiff y hyM, hvd_eq]
          exact ⟨fun hy => ⟨hyM, fun z hzy => hy z (zf_trans hM hyM hzy) hzy⟩,
            fun ⟨_, hy⟩ z _ hzy => hy hzy⟩
        · exact ⟨fun hyv => absurd (zf_trans hM hvM hyv) hyM, fun ⟨hy, _⟩ => absurd hy hyM⟩
      · have hne : ∃ z ∈ M, z ∈ γ := by
          by_contra h
          push Not at h
          refine hγlim.2.1 (ZFSet.ext fun z => ⟨fun hzγ => ?_,
            fun hz => (ZFSet.notMem_empty z hz).elim⟩)
          exact (h z (zf_trans hM hγM hzγ) hzγ).elim
        have hns : ¬ ∃ δ ∈ M, δ ∈ γ ∧
            IsSuccPred M 0 2 (Fin.cons δ (Fin.cons v (Fin.cons γ ![β, h]))) := by
          rintro ⟨δ, hδM, _, hsp⟩
          have heq := (isSuccPred_iff hM 0 2 _ hδM hγM).mp hsp
          exact not_limit_succ δ (heq ▸ hγlim)
        have hiff := hlim hne hns
        refine ZFSet.ext fun y => ?_
        rw [hV.2.2.2 γ hγα hγlim y]
        by_cases hyM : y ∈ M
        · rw [hiff y hyM]
          constructor
          · rintro ⟨δ, hδM, hδγ, vd, hvdM, hkvd', hyvd⟩
            have hkvd : kpair δ vd ∈ h :=
              (memKpairVar_iff hM 1 0 6 _ hδM hvdM).mp hkvd'
            have hδβ : δ ∈ ordSucc β := (isOrdinal_succ hβo).1 γ hγβ δ hδγ
            rw [ih δ hδγ hδβ vd hvdM hkvd] at hyvd
            exact ⟨δ, hδγ, hyvd⟩
          · rintro ⟨δ, hδγ, hyδ⟩
            have hδM : δ ∈ M := zf_trans hM hγM hδγ
            have hδβ : δ ∈ ordSucc β := (isOrdinal_succ hβo).1 γ hγβ δ hδγ
            have hδor : δ = β ∨ δ ∈ β := by simpa [ordSucc] using hδβ
            rcases hfun δ hδM hδor with ⟨vd, hvdM, hkvd', _⟩
            have hkvd : kpair δ vd ∈ h :=
              (memKpairVar_iff hM 1 0 3 _ hδM hvdM).mp hkvd'
            have hvd_eq : vd = V δ := ih δ hδγ hδβ vd hvdM hkvd
            refine ⟨δ, hδM, hδγ, vd, hvdM, ?_, hvd_eq.symm ▸ hyδ⟩
            exact (memKpairVar_iff hM 1 0 6 _ hδM hvdM).mpr hkvd
        · constructor
          · intro hyv; exact absurd (zf_trans hM hvM hyv) hyM
          · rintro ⟨δ, hδγ, hyδ⟩
            have hδα : δ ∈ ordSucc α := hαs.1 γ hγα δ hδγ
            exact absurd (zf_trans hM (hV.1 δ hδα) hyδ) hyM
    intro p
    constructor
    · intro hph
      have hpM : p ∈ M := zf_trans hM hhM hph
      rcases hdom p hpM hph with ⟨γ, hγM, v, hvM, hγor, hkp⟩
      have hp_eq : p = kpair γ v :=
        (isKpairPred_iff hM 2 1 0 (Fin.cons v (Fin.cons γ (Fin.cons p ![β, h])))
          hpM hγM hvM).mp hkp
      have hγβ : γ ∈ ordSucc β := by simpa [ordSucc] using hγor
      rw [hp_eq] at hph
      exact ⟨γ, hγβ, by rw [hp_eq, hval γ hγβ v hvM hph]⟩
    · rintro ⟨γ, hγβ, rfl⟩
      have hγor : γ = β ∨ γ ∈ β := by simpa [ordSucc] using hγβ
      have hγM : γ ∈ M := by
        rcases hγor with rfl | h1
        · exact hβM
        · exact zf_trans hM hβM h1
      rcases hfun γ hγM hγor with ⟨v, hvM, hkv', _⟩
      have hkv : kpair γ v ∈ h := (memKpairVar_iff hM 1 0 3 _ hγM hvM).mp hkv'
      rwa [← hval γ hγβ v hvM hkv]
  · intro hex
    have hpair_iff : ∀ γ v : ZFSet.{u}, kpair γ v ∈ h ↔ γ ∈ ordSucc β ∧ v = V γ := by
      intro γ v; rw [hex]
      constructor
      · rintro ⟨γ', hγ', heq⟩
        rcases kpair_inj heq with ⟨rfl, rfl⟩
        exact ⟨hγ', rfl⟩
      · rintro ⟨hγ, rfl⟩; exact ⟨γ, hγ, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro p hpM hph
      rcases (hex p).mp hph with ⟨γ, hγβ, hp_eq⟩
      have hγor : γ = β ∨ γ ∈ β := by simpa [ordSucc] using hγβ
      have hγM : γ ∈ M := hγor.elim (fun h => h ▸ hβM) (zf_trans hM hβM)
      have hvM : V γ ∈ M := hV.1 γ (hle_α γ hγβ)
      exact ⟨γ, hγM, V γ, hvM, hγor, (isKpairPred_iff hM 2 1 0 _ hpM hγM hvM).mpr hp_eq⟩
    · intro γ hγM hγor
      have hγβ : γ ∈ ordSucc β := by simpa [ordSucc] using hγor
      have hvM : V γ ∈ M := hV.1 γ (hle_α γ hγβ)
      refine ⟨V γ, hvM, (memKpairVar_iff hM 1 0 3 _ hγM hvM).mpr
        ((hpair_iff γ (V γ)).mpr ⟨hγβ, rfl⟩), fun v' hv'M hkv' => ?_⟩
      exact ((hpair_iff γ v').mp ((memKpairVar_iff hM 2 0 4 _ hγM hv'M).mp hkv')).2
    · intro γ hγM v hvM hγor hkv'
      have hγβ : γ ∈ ordSucc β := by simpa [ordSucc] using hγor
      have hγα : γ ∈ ordSucc α := hle_α γ hγβ
      have hv_eq : v = V γ :=
        ((hpair_iff γ v).mp ((memKpairVar_iff hM 1 0 3 _ hγM hvM).mp hkv')).2
      subst hv_eq
      refine ⟨?_, ?_, ?_⟩
      · intro h0
        have hγ0 : γ = ∅ := ZFSet.ext fun z =>
          ⟨fun hz => (h0 ⟨z, zf_trans hM hγM hz, hz⟩).elim,
           fun hz => (ZFSet.notMem_empty z hz).elim⟩
        rw [hγ0, hV.2.1]
        rintro ⟨z, _, hz⟩; exact ZFSet.notMem_empty z hz
      · intro δ hδM hδγ hsp vd hvdM hkvd' y hyM
        have hγeq : γ = ordSucc δ := (isSuccPred_iff hM 0 2 _ hδM hγM).mp hsp
        have hvd_eq : vd = V δ :=
          ((hpair_iff δ vd).mp ((memKpairVar_iff hM 1 0 5 _ hδM hvdM).mp hkvd')).2
        subst hvd_eq
        have hδα : δ ∈ α := mem_alpha_of_succ_le hα hγα hδγ
        rw [hγeq, hV.2.2.1 δ hδα, mem_relPow]
        exact ⟨fun ⟨_, hsub⟩ z _ hzy => hsub hzy,
          fun h => ⟨hyM, fun z hzy => h z (zf_trans hM hyM hzy) hzy⟩⟩
      · intro hne hns y _
        have hγ0 : γ ≠ ∅ := by rintro rfl; rcases hne with ⟨z, _, hz⟩; exact ZFSet.notMem_empty z hz
        have hγlim : IsLimitOrdinal γ := by
          rcases ord_cases (isOrdinal_of_mem hαs hγα) with h | ⟨δ, hδγ, hγeq⟩ | hl
          · exact absurd h hγ0
          · exfalso; refine hns ⟨δ, zf_trans hM hγM hδγ, hδγ, ?_⟩
            exact (isSuccPred_iff hM 0 2 _ (zf_trans hM hγM hδγ) hγM).mpr hγeq
          · exact hl
        rw [hV.2.2.2 γ hγα hγlim y]
        constructor
        · rintro ⟨δ, hδγ, hyδ⟩
          have hδM : δ ∈ M := zf_trans hM hγM hδγ
          have hδβ : δ ∈ ordSucc β := (isOrdinal_succ hβo).1 γ hγβ δ hδγ
          have hvδM : V δ ∈ M := hV.1 δ (hle_α δ hδβ)
          refine ⟨δ, hδM, hδγ, V δ, hvδM, ?_, hyδ⟩
          exact (memKpairVar_iff hM 1 0 6 _ hδM hvδM).mpr ((hpair_iff δ (V δ)).mpr ⟨hδβ, rfl⟩)
        · rintro ⟨δ, hδM, hδγ, vd, hvdM, hkvd', hyvd⟩
          have hvd_eq : vd = V δ :=
            ((hpair_iff δ vd).mp ((memKpairVar_iff hM 1 0 6 _ hδM hvdM).mp hkvd')).2
          exact ⟨δ, hδγ, hvd_eq ▸ hyvd⟩

private theorem exists_hierSeq {M : Set ZFSet.{u}} (hM : IsZFModel M) {α : ZFSet.{u}}
    (hαM : α ∈ M) (hα : IsOrdinal α) {V : ZFSet.{u} → ZFSet.{u}} (hV : IsRelHierarchy M α V) :
    ∃ h ∈ M, IsExactHierSeq V α h := by
  have hαs : IsOrdinal (ordSucc α) := isOrdinal_succ hα
  have hαsM : ordSucc α ∈ M := zf_insert hM hαM hαM
  suffices hall : ∀ β : ZFSet.{u}, β ∈ ordSucc α → ∃ h ∈ M, IsExactHierSeq V β h from
    hall α (by simp [ordSucc])
  intro β
  refine ZFSet.mem_wf.induction
    (C := fun β => β ∈ ordSucc α → ∃ h ∈ M, IsExactHierSeq V β h)
    β fun β ih hβs => ?_
  have hβM : β ∈ M := zf_trans hM hαsM hβs
  rcases ord_cases (isOrdinal_of_mem hαs hβs) with rfl | ⟨δ, hδβ, hβeq⟩ | hlim
  · refine ⟨{kpair ∅ (V ∅)}, zf_singleton hM (zf_kpair hM (zf_empty hM) (hV.1 ∅ hβs)),
      fun p => ?_⟩
    simp only [ZFSet.mem_singleton, ordSucc, ZFSet.mem_insert_iff, ZFSet.notMem_empty, or_false]
    exact ⟨fun h => ⟨∅, rfl, h⟩, by rintro ⟨_, rfl, rfl⟩; rfl⟩
  · have hδs : δ ∈ ordSucc α := hαs.1 β hβs δ hδβ
    rcases ih δ hδβ hδs with ⟨hδ, hhδM, hhδ⟩
    refine ⟨insert (kpair β (V β)) hδ,
      zf_insert hM (zf_kpair hM hβM (hV.1 β hβs)) hhδM, fun p => ?_⟩
    rw [ZFSet.mem_insert_iff, hhδ p]
    constructor
    · rintro (rfl | ⟨γ, hγδ, rfl⟩)
      · exact ⟨β, by simp [ordSucc], rfl⟩
      · exact ⟨γ, by rw [hβeq]; exact ZFSet.mem_insert_iff.mpr (Or.inr hγδ), rfl⟩
    · rintro ⟨γ, hγβ, rfl⟩
      simp only [ordSucc, ZFSet.mem_insert_iff] at hγβ
      rcases hγβ with rfl | hγβ
      · exact Or.inl rfl
      · rw [hβeq] at hγβ; exact Or.inr ⟨γ, hγβ, rfl⟩
  · obtain ⟨fam', hfam'M, hfam'⟩ := zf_repl hM hβM
      (R := fun γ h => HierSeqPred M ![γ, h]) (isDef_hierSeqPred M)
      (fun _ _ _ _ => Iff.rfl)
      (fun γ hγβ h₁ hh₁M h₂ hh₂M hr₁ hr₂ => by
        have hγs := hαs.1 β hβs γ hγβ
        have hγM := zf_trans hM hβM hγβ
        have e₁ := (hierSeqPred_iff_exact hM hα hV hγs hγM hh₁M).mp hr₁
        have e₂ := (hierSeqPred_iff_exact hM hα hV hγs hγM hh₂M).mp hr₂
        exact ZFSet.ext fun p => (e₁ p).trans (e₂ p).symm)
    let htot : ZFSet.{u} := insert (kpair β (V β)) fam'.sUnion
    have htotM : htot ∈ M :=
      zf_insert hM (zf_kpair hM hβM (hV.1 β hβs)) (zf_sUnion hM hfam'M)
    refine ⟨htot, htotM, fun p => ?_⟩
    simp only [htot, ZFSet.mem_insert_iff, ZFSet.mem_sUnion]
    constructor
    · rintro (rfl | ⟨hγ, hhγF, hphγ⟩)
      · exact ⟨β, by simp [ordSucc], rfl⟩
      · rcases (hfam' hγ).mp hhγF with ⟨hhγM, γ, hγβ, hpred⟩
        have hγs := hαs.1 β hβs γ hγβ
        have he := (hierSeqPred_iff_exact hM hα hV hγs (zf_trans hM hβM hγβ) hhγM).mp hpred
        rcases (he p).mp hphγ with ⟨η, hηγ, rfl⟩
        have hηβ : η ∈ β := by
          simp only [ordSucc, ZFSet.mem_insert_iff] at hηγ
          rcases hηγ with rfl | hηγ
          · exact hγβ
          · exact hlim.1.1 γ hγβ η hηγ
        exact ⟨η, ZFSet.mem_insert_iff.mpr (Or.inr hηβ), rfl⟩
    · rintro ⟨γ, hγβ, rfl⟩
      simp only [ordSucc, ZFSet.mem_insert_iff] at hγβ
      rcases hγβ with rfl | hγβ
      · exact Or.inl rfl
      · have hγs := hαs.1 β hβs γ hγβ
        rcases ih γ hγβ hγs with ⟨hγ, hhγM, he⟩
        have hpred := (hierSeqPred_iff_exact hM hα hV hγs (zf_trans hM hβM hγβ) hhγM).mpr he
        exact Or.inr ⟨hγ, (hfam' hγ).mpr ⟨hhγM, γ, hγβ, hpred⟩,
          (he _).mpr ⟨γ, by simp [ordSucc], rfl⟩⟩

/-! ## Section 4: Recovering the singleton map `x ↦ j({x})` and Cantor diagonalization -/

private theorem edge_iff_inter {N : Set ZFSet.{u}} {Vα E : ZFSet.{u}} {j : ZFSet.{u} → ZFSet.{u}}
    (hBij : Set.BijOn j {a | a ∈ relPow N Vα} {x | x ∈ Vα})
    (hE : ∀ z : ZFSet.{u}, z ∈ E ↔
      ∃ a : ZFSet.{u}, a ∈ relPow N Vα ∧
      ∃ b : ZFSet.{u}, b ∈ relPow N Vα ∧
      (∃ w : ZFSet.{u}, w ∈ a ∧ w ∈ b) ∧
      z = ({j a, j b} : ZFSet.{u}))
    {a b : ZFSet.{u}} (ha : a ∈ relPow N Vα) (hb : b ∈ relPow N Vα) :
    ({j a, j b} : ZFSet.{u}) ∈ E ↔ ∃ w : ZFSet.{u}, w ∈ a ∧ w ∈ b := by
  rw [hE]
  constructor
  · rintro ⟨a', ha', b', hb', ⟨w, hwa', hwb'⟩, heq⟩
    have h1 : j a' ∈ ({j a, j b} : ZFSet.{u}) := by rw [heq]; simp
    have h2 : j b' ∈ ({j a, j b} : ZFSet.{u}) := by rw [heq]; simp
    simp only [ZFSet.mem_pair] at h1 h2
    by_cases hab : a' = b'
    · subst hab
      have h3 : j a ∈ ({j a', j a'} : ZFSet.{u}) := by rw [← heq]; simp
      have h4 : j b ∈ ({j a', j a'} : ZFSet.{u}) := by rw [← heq]; simp
      have haa : a = a' := hBij.injOn ha ha' (by simpa using h3)
      have hba : b = a' := hBij.injOn hb ha' (by simpa using h4)
      subst haa; subst hba; exact ⟨w, hwa', hwb'⟩
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (hBij.injOn ha' hb' (h1.trans h2.symm)) hab
      · rw [← hBij.injOn ha' ha h1, ← hBij.injOn hb' hb h2]; exact ⟨w, hwa', hwb'⟩
      · rw [← hBij.injOn hb' ha h2, ← hBij.injOn ha' hb h1]; exact ⟨w, hwb', hwa'⟩
      · exact absurd (hBij.injOn ha' hb' (h1.trans h2.symm)) hab
  · intro hw; exact ⟨a, ha, b, hb, hw, rfl⟩

/-- Unique-step lemma: if `x ⊆ Vδ` and `x ∉ Vδ` (with `Vδ` transitive), the unique `t ∈ A₀ \ j[{Vδ}]`
with `∃ u ∈ C₀, F(u) = j[{x}] ∪ {t}` is `t = j {x}`. -/
private theorem step_unique {N : Set ZFSet.{u}} (hN : IsZFModel N)
    {Vα Vδ : ZFSet.{u}} (hVαM : Vα ∈ N) (hVαT : IsTransitiveElem Vα)
    (hVδT : IsTransitiveElem Vδ) (hVδsub : Vδ ⊆ Vα)
    {j : ZFSet.{u} → ZFSet.{u}}
    (hBij : Set.BijOn j {a | a ∈ relPow N Vα} {x | x ∈ Vα})
    {x : ZFSet.{u}} (hxVα : x ∈ Vα) (hxsub : x ⊆ Vδ) (hxnot : x ∉ Vδ) :
    let sing := fun z : ZFSet.{u} => j ({z} : ZFSet.{u})
    (sing x ∉ sing '' {z | z ∈ Vδ} ∧
      ∀ s : ZFSet.{u}, (∃ z : ZFSet.{u}, z ∈ ordSucc x ∧ s = sing z) ↔
        (s = sing x ∨ ∃ z : ZFSet.{u}, z ∈ x ∧ s = sing z)) ∧
    ∀ q y : ZFSet.{u}, q ∈ Vα → y ∈ Vα →
      sing q ∉ sing '' {z | z ∈ Vδ} →
      (∀ s : ZFSet.{u}, (∃ z : ZFSet.{u}, z ∈ ordSucc y ∧ s = sing z) ↔
        (s = sing q ∨ ∃ z : ZFSet.{u}, z ∈ x ∧ s = sing z)) →
      q = x := by
  have hsing_mem : ∀ z : ZFSet.{u}, z ∈ Vα → ({z} : ZFSet.{u}) ∈ relPow N Vα := fun z hz =>
    mem_relPow.mpr ⟨zf_singleton hN (zf_trans hN hVαM hz),
      fun w hw => (ZFSet.mem_singleton.mp hw) ▸ hz⟩
  have hsing_inj : ∀ z₁ z₂ : ZFSet.{u}, z₁ ∈ Vα → z₂ ∈ Vα →
      j ({z₁} : ZFSet.{u}) = j ({z₂} : ZFSet.{u}) → z₁ = z₂ := fun z₁ z₂ h₁ h₂ heq => by
    have hs := hBij.injOn (hsing_mem z₁ h₁) (hsing_mem z₂ h₂) heq
    have : z₁ ∈ ({z₂} : ZFSet.{u}) := by rw [← hs]; simp
    exact ZFSet.mem_singleton.mp this
  refine ⟨⟨?_, fun s => ?_⟩, fun q y hqV hyV hqnot hiff => ?_⟩
  · rintro ⟨z, hzδ, hzx⟩
    exact hxnot (hsing_inj z x (hVδsub hzδ) hxVα hzx ▸ hzδ)
  · simp only [ordSucc, ZFSet.mem_insert_iff]
    constructor
    · rintro ⟨z, rfl | hzx, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨z, hzx, rfl⟩
    · rintro (rfl | ⟨z, hzx, rfl⟩)
      · exact ⟨x, Or.inl rfl, rfl⟩
      · exact ⟨z, Or.inr hzx, rfl⟩
  · have hqδ : q ∉ Vδ := fun hq => hqnot ⟨q, hq, rfl⟩
    have hext : ordSucc y = insert q x := by
      refine ZFSet.ext fun z => ?_
      rw [ordSucc, ZFSet.mem_insert_iff, ZFSet.mem_insert_iff]
      constructor
      · intro hzy
        have hzV : z ∈ Vα := hzy.elim (fun h => h ▸ hyV) (hVαT y hyV z)
        have hzy' : z ∈ ordSucc y := ZFSet.mem_insert_iff.mpr hzy
        rcases (hiff (j {z})).mp ⟨z, hzy', rfl⟩ with h1 | ⟨w, hwx, h1⟩
        · exact Or.inl (hsing_inj z q hzV hqV h1)
        · rw [hsing_inj z w hzV (hVδsub (hxsub hwx)) h1]; exact Or.inr hwx
      · intro hzx
        have hzV : z ∈ Vα := by
          rcases hzx with rfl | hzx
          · exact hqV
          · exact hVδsub (hxsub hzx)
        have hrhs : j ({z} : ZFSet.{u}) = j {q} ∨ ∃ w ∈ x, j ({z} : ZFSet.{u}) = j {w} :=
          hzx.imp (fun h => by rw [h]) (fun h => ⟨z, h, rfl⟩)
        rcases (hiff (j {z})).mpr hrhs with ⟨w, hwy, hwz⟩
        have hwV : w ∈ Vα := by
          simp only [ordSucc, ZFSet.mem_insert_iff] at hwy
          exact hwy.elim (fun h => h ▸ hyV) (hVαT y hyV w)
        have hzw : z = w := hsing_inj z w hzV hwV hwz
        rw [hzw]
        simpa [ordSucc] using hwy
    have hqy_mem : q ∈ ordSucc y := by rw [hext]; simp
    simp only [ordSucc, ZFSet.mem_insert_iff] at hqy_mem
    have hqy : q = y := by
      rcases hqy_mem with h | hqy
      · exact h
      · exfalso
        have hne : y ≠ q := fun he => zf_not_mem_self y (he ▸ hqy)
        have hy_in : y ∈ insert q x := by rw [← hext]; simp [ordSucc]
        have hyx : y ∈ x := (ZFSet.mem_insert_iff.mp hy_in).resolve_left hne
        exact hqδ (hVδT y (hxsub hyx) q hqy)
    subst hqy
    refine (ZFSet.ext fun z => ?_).symm
    constructor
    · intro hzx
      have hz_in : z ∈ ordSucc q := by rw [hext]; exact ZFSet.mem_insert_iff.mpr (Or.inr hzx)
      have hne : z ≠ q := fun he => hqδ (he ▸ hxsub hzx)
      exact (ZFSet.mem_insert_iff.mp hz_in).resolve_left hne
    · intro hzq
      have hne : z ≠ q := fun he => zf_not_mem_self q (he ▸ hzq)
      have hz_in : z ∈ insert q x := by rw [← hext]; exact ZFSet.mem_insert_iff.mpr (Or.inr hzq)
      exact (ZFSet.mem_insert_iff.mp hz_in).resolve_left hne

private def SigmaPred (N : Set ZFSet.{u}) (hSeq A₀ C₀ E : ZFSet.{u})
    (env : Fin 2 → ZFSet.{u}) : Prop :=
  ∃ vβ ∈ N, MemKpairConst N hSeq 1 0 (Fin.cons vβ env) ∧
    (∀ p ∈ N, p ∈ env 1 →
      ∃ x ∈ N, ∃ t ∈ N, x ∈ vβ ∧ t ∈ A₀ ∧
        IsKpairPred N 2 1 0 (Fin.cons t (Fin.cons x (Fin.cons p (Fin.cons vβ env))))) ∧
    (∀ x ∈ N, x ∈ vβ →
      ∃ t ∈ N, MemKpairVar N 1 0 4 (Fin.cons t (Fin.cons x (Fin.cons vβ env)))) ∧
    (∀ δ ∈ N, δ ∈ env 0 →
      ∀ δs ∈ N, IsSuccPred N 1 0 (Fin.cons δs (Fin.cons δ (Fin.cons vβ env))) →
      ∀ vδ ∈ N, MemKpairConst N hSeq 2 0
        (Fin.cons vδ (Fin.cons δs (Fin.cons δ (Fin.cons vβ env)))) →
      ∀ vδs ∈ N, MemKpairConst N hSeq 2 0
        (Fin.cons vδs (Fin.cons vδ (Fin.cons δs (Fin.cons δ (Fin.cons vβ env))))) →
      ∀ x ∈ N, x ∈ vδs → ¬ x ∈ vδ →
      ∀ t ∈ N, MemKpairVar N 1 0 8
        (Fin.cons t (Fin.cons x
          (Fin.cons vδs (Fin.cons vδ (Fin.cons δs (Fin.cons δ (Fin.cons vβ env))))))) →
      (¬ ∃ y ∈ N, y ∈ vδ ∧ MemKpairVar N 0 1 9
        (Fin.cons y (Fin.cons t (Fin.cons x
          (Fin.cons vδs (Fin.cons vδ (Fin.cons δs (Fin.cons δ (Fin.cons vβ env))))))))) ∧
      (∃ u ∈ N, u ∈ C₀ ∧ ∀ s ∈ N,
        (s ∈ A₀ ∧ EdgePred N E 0 1
          (Fin.cons s (Fin.cons u (Fin.cons t (Fin.cons x
            (Fin.cons vδs (Fin.cons vδ (Fin.cons δs (Fin.cons δ (Fin.cons vβ env)))))))))) ↔
        (s = t ∨ ∃ z ∈ N, z ∈ x ∧ MemKpairVar N 0 1 11
          (Fin.cons z (Fin.cons s (Fin.cons u (Fin.cons t (Fin.cons x
            (Fin.cons vδs (Fin.cons vδ (Fin.cons δs (Fin.cons δ (Fin.cons vβ env)))))))))))))

private theorem isDef_sigmaPred {N : Set ZFSet.{u}} {hSeq A₀ C₀ E : ZFSet.{u}}
    (hh : hSeq ∈ N) (hA : A₀ ∈ N) (hC : C₀ ∈ N) (hE : E ∈ N) :
    IsDef N (SigmaPred N hSeq A₀ C₀ E) := by
  unfold SigmaPred
  have hs1 := isDef_all (n := 3) (isDef_imp (isDef_mem N 0 3)
    (isDef_ex (isDef_ex (isDef_and (isDef_mem N 1 3)
      (isDef_and (isDef_mem_const N 0 hA) (isDef_isKpair N 2 1 0))))))
  have hs2 := isDef_all (n := 3) (isDef_imp (isDef_mem N 0 1)
    (isDef_ex (isDef_memKpairVar N 1 0 4)))
  have hs3 := isDef_all (n := 3) (isDef_imp (isDef_mem N 0 2)
      (isDef_all (isDef_imp (isDef_isSucc N 1 0)
        (isDef_all (isDef_imp (isDef_memKpairConst hh 2 0)
          (isDef_all (isDef_imp (isDef_memKpairConst hh 2 0)
            (isDef_all (isDef_imp (isDef_mem N 0 1)
              (isDef_imp (isDef_not (isDef_mem N 0 2))
                (isDef_all (isDef_imp (isDef_memKpairVar N 1 0 8)
                  (isDef_and
                    (isDef_not (isDef_ex (isDef_and (isDef_mem N 0 4)
                      (isDef_memKpairVar N 0 1 9))))
                    (isDef_ex (isDef_and (isDef_mem_const N 0 hC)
                      (isDef_all (isDef_iff
                        (isDef_and (isDef_mem_const N 0 hA) (isDef_edge hE 0 1))
                        (isDef_or (isDef_eq N 0 2)
                          (isDef_ex (isDef_and (isDef_mem N 0 4)
                            (isDef_memKpairVar N 0 1 11)))))))))))))))))))))
  exact isDef_ex (isDef_and (isDef_memKpairConst hh 1 0)
    (isDef_and hs1 (isDef_and hs2 hs3)))

private def IsExactSigma (V : ZFSet.{u} → ZFSet.{u}) (j : ZFSet.{u} → ZFSet.{u})
    (β g : ZFSet.{u}) : Prop :=
  ∀ p : ZFSet.{u}, p ∈ g ↔ ∃ x : ZFSet.{u}, x ∈ V β ∧ p = kpair x (j {x})

private theorem no_intersection_pair_set {N : Set ZFSet.{u}} {α : ZFSet.{u}}
    {j : ZFSet.{u} → ZFSet.{u}} (hModel : IsZFjAlphaModel N α j) :
    ¬ HasIntersectionPairSet N α j := by
  rcases hModel with ⟨hN, hαN, hαOrd, V, hV, hBij, hImg⟩
  rintro ⟨V', hV', E, hEN, hE⟩
  have hαs : IsOrdinal (ordSucc α) := isOrdinal_succ hαOrd
  have hαsN : ordSucc α ∈ N := zf_insert hN hαN hαN
  have hVeq : V' α = V α := relHierarchy_unique hαOrd hV' hV α (by simp [ordSucc])
  rw [hVeq] at hE
  set Vα : ZFSet.{u} := V α
  set Vα1 : ZFSet.{u} := relPow N Vα
  set Vα2 : ZFSet.{u} := relPow N Vα1
  have hVαN : Vα ∈ N := hV.1 α (by simp [ordSucc])
  have hVα1N : Vα1 ∈ N := zf_relPow hN hVαN
  have hVαT : IsTransitiveElem Vα := relHierarchy_trans hN hαOrd hV α (by simp [ordSucc])
  have hsing_mem : ∀ x : ZFSet.{u}, x ∈ Vα → ({x} : ZFSet.{u}) ∈ Vα1 := fun x hx =>
    mem_relPow.mpr ⟨zf_singleton hN (zf_trans hN hVαN hx),
      fun z hz => (ZFSet.mem_singleton.mp hz) ▸ hx⟩
  have hsing_in_Vα : ∀ x : ZFSet.{u}, x ∈ Vα → j {x} ∈ Vα := fun x hx =>
    hBij.mapsTo (hsing_mem x hx)
  have hsucc_mem : ∀ x : ZFSet.{u}, x ∈ Vα → ordSucc x ∈ Vα1 := fun x hx =>
    mem_relPow.mpr ⟨zf_insert hN (zf_trans hN hVαN hx) (zf_trans hN hVαN hx), fun z hz => by
      simp only [ordSucc, ZFSet.mem_insert_iff] at hz
      exact hz.elim (fun h => h ▸ hx) (hVαT x hx z)⟩
  have hedge : ∀ {a b : ZFSet.{u}}, a ∈ Vα1 → b ∈ Vα1 →
      (({j a, j b} : ZFSet.{u}) ∈ E ↔ ∃ w : ZFSet.{u}, w ∈ a ∧ w ∈ b) :=
    fun ha hb => edge_iff_inter hBij hE ha hb

  -- Step 1: First-order define the atom set `A₀ = {j {x} | x ∈ Vα} ∈ N`.
  let AtomQ : ZFSet.{u} → Prop := fun s =>
    (∃ v ∈ N, v ∈ Vα ∧ ({s, v} : ZFSet.{u}) ∈ E) ∧
    ∀ u ∈ N, u ∈ Vα → (∃ v ∈ N, v ∈ Vα ∧ ({u, v} : ZFSet.{u}) ∈ E) →
      (∀ v ∈ N, v ∈ Vα → ({u, v} : ZFSet.{u}) ∈ E → ({s, v} : ZFSet.{u}) ∈ E) →
      (∀ v ∈ N, v ∈ Vα → ({s, v} : ZFSet.{u}) ∈ E → ({u, v} : ZFSet.{u}) ∈ E)
  let AtomP : (Fin 1 → ZFSet.{u}) → Prop := fun env =>
    (∃ v ∈ N, v ∈ Vα ∧ EdgePred N E 1 0 (Fin.cons v env)) ∧
    ∀ u ∈ N, u ∈ Vα → (∃ v ∈ N, v ∈ Vα ∧ EdgePred N E 1 0 (Fin.cons v (Fin.cons u env))) →
      (∀ v ∈ N, v ∈ Vα → EdgePred N E 1 0 (Fin.cons v (Fin.cons u env)) →
        EdgePred N E 2 0 (Fin.cons v (Fin.cons u env))) →
      (∀ v ∈ N, v ∈ Vα → EdgePred N E 2 0 (Fin.cons v (Fin.cons u env)) →
        EdgePred N E 1 0 (Fin.cons v (Fin.cons u env)))
  have hAtomDef : IsDef N AtomP :=
    isDef_and (isDef_ex (isDef_and (isDef_mem_const N 0 hVαN) (isDef_edge hEN 1 0)))
      (isDef_all (isDef_imp (isDef_mem_const N 0 hVαN)
        (isDef_imp (isDef_ex (isDef_and (isDef_mem_const N 0 hVαN) (isDef_edge hEN 1 0)))
          (isDef_imp
            (isDef_all (isDef_imp (isDef_mem_const N 0 hVαN)
              (isDef_imp (isDef_edge hEN 1 0) (isDef_edge hEN 2 0))))
            (isDef_all (isDef_imp (isDef_mem_const N 0 hVαN)
              (isDef_imp (isDef_edge hEN 2 0) (isDef_edge hEN 1 0))))))))
  let A₀ : ZFSet.{u} := ZFSet.sep AtomQ Vα
  have hA₀N : A₀ ∈ N := zf_sep hN hVαN hAtomDef fun s hsN => by
    simp only [AtomP, AtomQ]
    refine and_congr
      (exists_congr fun v => and_congr_right fun hvN => and_congr_right fun _ =>
        edgePred_iff hN 1 0 (Fin.cons v fun _ => s) hsN hvN)
      (forall_congr' fun u => imp_congr_right fun huN => imp_congr_right fun _ =>
        imp_congr
          (exists_congr fun v => and_congr_right fun hvN => and_congr_right fun _ =>
            edgePred_iff hN 1 0 (Fin.cons v (Fin.cons u fun _ => s)) huN hvN)
          (imp_congr
            (forall_congr' fun v => imp_congr_right fun hvN => imp_congr_right fun _ =>
              imp_congr (edgePred_iff hN 1 0 _ huN hvN) (edgePred_iff hN 2 0 _ hsN hvN))
            (forall_congr' fun v => imp_congr_right fun hvN => imp_congr_right fun _ =>
              imp_congr (edgePred_iff hN 2 0 _ hsN hvN) (edgePred_iff hN 1 0 _ huN hvN))))
  have hmem_A₀ : ∀ s : ZFSet.{u}, s ∈ A₀ ↔ ∃ x : ZFSet.{u}, x ∈ Vα ∧ s = j {x} := by
    intro s
    simp only [A₀, ZFSet.mem_sep]
    constructor
    · rintro ⟨hsV, ⟨v₀, _, hv₀V, hsv₀⟩, hmin⟩
      rcases hBij.surjOn hsV with ⟨a, ha1, rfl⟩
      rcases hBij.surjOn hv₀V with ⟨b₀, hb₀1, rfl⟩
      rcases (hedge ha1 hb₀1).mp hsv₀ with ⟨x, hxa, _⟩
      have hxV : x ∈ Vα := (mem_relPow.mp ha1).2 hxa
      have hxs : ({x} : ZFSet.{u}) ∈ Vα1 := hsing_mem x hxV
      have hjxV : j {x} ∈ Vα := hsing_in_Vα x hxV
      have hjxN : j {x} ∈ N := zf_trans hN hVαN hjxV
      have hnon : ∃ v ∈ N, v ∈ Vα ∧ ({j {x}, v} : ZFSet.{u}) ∈ E :=
        ⟨j {x}, hjxN, hjxV, (hedge hxs hxs).mpr ⟨x, by simp, by simp⟩⟩
      have hsub : ∀ v ∈ N, v ∈ Vα →
          ({j {x}, v} : ZFSet.{u}) ∈ E → ({j a, v} : ZFSet.{u}) ∈ E := by
        intro v _ hvV hjxv
        rcases hBij.surjOn hvV with ⟨b, hb1, rfl⟩
        rcases (hedge hxs hb1).mp hjxv with ⟨w, hwx, hwb⟩
        rw [ZFSet.mem_singleton.mp hwx] at hwb
        exact (hedge ha1 hb1).mpr ⟨x, hxa, hwb⟩
      have hrev := hmin (j {x}) hjxN hjxV hnon hsub
      have ha_eq : a = {x} := by
        refine ZFSet.ext fun y => ?_
        rw [ZFSet.mem_singleton]
        refine ⟨fun hya => ?_, fun h => h ▸ hxa⟩
        have hyV : y ∈ Vα := (mem_relPow.mp ha1).2 hya
        have hys : ({y} : ZFSet.{u}) ∈ Vα1 := hsing_mem y hyV
        have hjyV : j {y} ∈ Vα := hsing_in_Vα y hyV
        have he1 : ({j a, j {y}} : ZFSet.{u}) ∈ E :=
          (hedge ha1 hys).mpr ⟨y, hya, by simp⟩
        have he2 : ({j {x}, j {y}} : ZFSet.{u}) ∈ E :=
          hrev (j {y}) (zf_trans hN hVαN hjyV) hjyV he1
        rcases (hedge hxs hys).mp he2 with ⟨w, hwx, hwy⟩
        exact (ZFSet.mem_singleton.mp hwy).symm.trans (ZFSet.mem_singleton.mp hwx)
      exact ⟨x, hxV, ha_eq ▸ rfl⟩
    · rintro ⟨x, hxV, rfl⟩
      have hxs : ({x} : ZFSet.{u}) ∈ Vα1 := hsing_mem x hxV
      have hjxV : j {x} ∈ Vα := hsing_in_Vα x hxV
      refine ⟨hjxV, ⟨j {x}, zf_trans hN hVαN hjxV, hjxV,
        (hedge hxs hxs).mpr ⟨x, by simp, by simp⟩⟩, ?_⟩
      intro u _ huV ⟨v₁, _, hv₁V, huv₁⟩ hsub v _ hvV hjxv
      rcases hBij.surjOn huV with ⟨c, hc1, rfl⟩
      rcases hBij.surjOn hv₁V with ⟨b₁, hb₁1, rfl⟩
      rcases (hedge hc1 hb₁1).mp huv₁ with ⟨y, hyc, _⟩
      have hyV : y ∈ Vα := (mem_relPow.mp hc1).2 hyc
      have hys : ({y} : ZFSet.{u}) ∈ Vα1 := hsing_mem y hyV
      have hjyV : j {y} ∈ Vα := hsing_in_Vα y hyV
      have he1 : ({j c, j {y}} : ZFSet.{u}) ∈ E := (hedge hc1 hys).mpr ⟨y, hyc, by simp⟩
      have he2 : ({j {x}, j {y}} : ZFSet.{u}) ∈ E :=
        hsub (j {y}) (zf_trans hN hVαN hjyV) hjyV he1
      rcases (hedge hxs hys).mp he2 with ⟨w, hwx, hwy⟩
      have hxy : x = y := (ZFSet.mem_singleton.mp hwx).symm.trans (ZFSet.mem_singleton.mp hwy)
      rcases hBij.surjOn hvV with ⟨b, hb1, rfl⟩
      rcases (hedge hxs hb1).mp hjxv with ⟨w', hwx', hwb'⟩
      rw [ZFSet.mem_singleton.mp hwx'] at hwb'
      exact (hedge hc1 hb1).mpr ⟨x, hxy ▸ hyc, hwb'⟩

  have hF_spec : ∀ {b : ZFSet.{u}}, b ∈ Vα1 → ∀ s : ZFSet.{u},
      (s ∈ A₀ ∧ ({s, j b} : ZFSet.{u}) ∈ E) ↔ ∃ z : ZFSet.{u}, z ∈ b ∧ s = j {z} := by
    intro b hb1 s
    constructor
    · rintro ⟨hsA, hsb⟩
      rcases (hmem_A₀ s).mp hsA with ⟨z, hzV, rfl⟩
      rcases (hedge (hsing_mem z hzV) hb1).mp hsb with ⟨w, hwz, hwb⟩
      rw [ZFSet.mem_singleton.mp hwz] at hwb
      exact ⟨z, hwb, rfl⟩
    · rintro ⟨z, hzb, rfl⟩
      have hzV : z ∈ Vα := (mem_relPow.mp hb1).2 hzb
      exact ⟨(hmem_A₀ _).mpr ⟨z, hzV, rfl⟩,
        (hedge (hsing_mem z hzV) hb1).mpr ⟨z, by simp, hzb⟩⟩

  -- Step 2: Build `S_succ = {ordSucc x | x ∈ Vα} ∈ Vα2` and take `C₀ = j[S_succ] ∈ N`.
  obtain ⟨Ssucc, hSsuccN, hSsucc⟩ := zf_repl hN hVαN
    (R := fun x y => y = ordSucc x) (isDef_isSucc N 0 1)
    (fun x hx y hy => isSuccPred_iff hN 0 1 ![x, y] hx hy)
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2.symm)
  have hSsucc2 : Ssucc ∈ Vα2 := mem_relPow.mpr ⟨hSsuccN, fun y hy => by
    rcases (hSsucc y).mp hy with ⟨_, x, hxV, rfl⟩
    exact hsucc_mem x hxV⟩
  rcases (hImg Ssucc hSsucc2).1 with ⟨C₀, hC₀N, hC₀⟩
  have hmem_C₀ : ∀ u : ZFSet.{u}, u ∈ C₀ ↔ ∃ x : ZFSet.{u}, x ∈ Vα ∧ u = j (ordSucc x) := by
    intro u; rw [hC₀ u]
    constructor
    · rintro ⟨a, haS, rfl⟩
      rcases (hSsucc a).mp haS with ⟨_, x, hxV, rfl⟩
      exact ⟨x, hxV, rfl⟩
    · rintro ⟨x, hxV, rfl⟩
      have hxN := zf_trans hN hVαN hxV
      exact ⟨ordSucc x, (hSsucc _).mpr ⟨zf_insert hN hxN hxN, x, hxV, rfl⟩, rfl⟩

  -- Step 3: Internalize `hSeq = {(γ, V γ) | γ ≤ α} ∈ N`.
  rcases exists_hierSeq hN hαN hαOrd hV with ⟨hSeq, hhSeqN, hhSeq⟩
  have hhSeq_iff : ∀ γ v : ZFSet.{u}, kpair γ v ∈ hSeq ↔ γ ∈ ordSucc α ∧ v = V γ := by
    intro γ v; rw [hhSeq]
    exact ⟨by rintro ⟨γ', hγ', h⟩; rcases kpair_inj h with ⟨rfl, rfl⟩; exact ⟨hγ', rfl⟩,
      by rintro ⟨hγ, rfl⟩; exact ⟨γ, hγ, rfl⟩⟩

  -- Step 4: Show `SigmaPred N hSeq A₀ C₀ E ![β, g] ↔ IsExactSigma V j β g` for all `β ≤ α`.
  have hsigma_iff : ∀ {β g : ZFSet.{u}}, β ∈ ordSucc α → g ∈ N →
      (SigmaPred N hSeq A₀ C₀ E ![β, g] ↔ IsExactSigma V j β g) := by
    intro β g hβs hgN
    have hβN : β ∈ N := zf_trans hN hαsN hβs
    have hβo : IsOrdinal β := isOrdinal_of_mem hαs hβs
    constructor
    · rintro ⟨vβ, hvβN, hkvβ, hdom, htot, hstep⟩
      have hvβ_eq : vβ = V β :=
        ((hhSeq_iff β vβ).mp ((memKpairConst_iff hN 1 0 _ hβN hvβN).mp hkvβ)).2
      subst hvβ_eq
      have hval : ∀ γ : ZFSet.{u}, γ ∈ ordSucc β →
          ∀ x : ZFSet.{u}, x ∈ V γ → ∀ t ∈ N, kpair x t ∈ g → t = j {x} := by
        intro γ
        refine ZFSet.mem_wf.induction
          (C := fun γ => γ ∈ ordSucc β →
            ∀ x, x ∈ V γ → ∀ t ∈ N, kpair x t ∈ g → t = j {x})
          γ fun γ ih hγβ x hxγ t htN hkxt => ?_
        have hγα : γ ∈ ordSucc α := by
          simp only [ordSucc, ZFSet.mem_insert_iff] at hγβ
          exact hγβ.elim (fun h => h ▸ hβs) (hαs.1 β hβs γ)
        rcases relHierarchy_rank hαOrd hV γ hγα x hxγ with ⟨δ, hδγ, hxδs, hxnotδ⟩
        have hδβ : δ ∈ β := by
          simp only [ordSucc, ZFSet.mem_insert_iff] at hγβ
          exact hγβ.elim (fun h => h ▸ hδγ) (fun h => hβo.1 γ h δ hδγ)
        have hδα : δ ∈ α := mem_alpha_of_succ_le hαOrd hβs hδβ
        have hδsα : ordSucc δ ∈ ordSucc α := by
          rcases ord_trichotomy (ordSucc δ) (isOrdinal_succ (isOrdinal_of_mem hαOrd hδα))
              α hαOrd with h | rfl | h
          · exact ZFSet.mem_insert_iff.mpr (Or.inr h)
          · simp [ordSucc]
          · simp only [ordSucc, ZFSet.mem_insert_iff] at h
            exact (h.elim (fun he => zf_not_mem_self α (he ▸ hδα))
              (fun hm => zf_not_mem_cycle hδα hm)).elim
        have hδs : δ ∈ ordSucc α := ZFSet.mem_insert_iff.mpr (Or.inr hδα)
        have hδN : δ ∈ N := zf_trans hN hβN hδβ
        have hδsN : ordSucc δ ∈ N := zf_insert hN hδN hδN
        have hvδN : V δ ∈ N := hV.1 δ hδs
        have hvδsN : V (ordSucc δ) ∈ N := hV.1 (ordSucc δ) hδsα
        have hxN : x ∈ N := zf_trans hN hvδsN hxδs
        have hxVα : x ∈ Vα := by
          simp only [ordSucc, ZFSet.mem_insert_iff] at hδsα
          rcases hδsα with heq | hlt
          · change x ∈ V α; rwa [← heq]
          · exact relHierarchy_mono hN hαOrd hV α (by simp [ordSucc]) (ordSucc δ) hlt hxδs
        have hVδsub : V δ ⊆ Vα :=
          relHierarchy_mono hN hαOrd hV α (by simp [ordSucc]) δ hδα
        have hxsub : x ⊆ V δ := by
          rw [hV.2.2.1 δ hδα] at hxδs; exact (mem_relPow.mp hxδs).2
        have hih_δ : ∀ z : ZFSet.{u}, z ∈ V δ → ∀ s ∈ N, kpair z s ∈ g → s = j {z} :=
          ih δ hδγ (ZFSet.mem_insert_iff.mpr (Or.inr hδβ))
        have htot_δ : ∀ z : ZFSet.{u}, z ∈ V δ → kpair z (j {z}) ∈ g := fun z hz => by
          have hzβ : z ∈ V β := relHierarchy_mono hN hαOrd hV β hβs δ hδβ hz
          have hzN : z ∈ N := zf_trans hN hvδN hz
          rcases htot z hzN hzβ with ⟨s, hsN, hkzs'⟩
          have hkzs : kpair z s ∈ g := (memKpairVar_iff hN 1 0 4 _ hzN hsN).mp hkzs'
          rwa [← hih_δ z hz s hsN hkzs]
        rcases hstep δ hδN hδβ (ordSucc δ) hδsN
          ((isSuccPred_iff hN 1 0 _ hδN hδsN).mpr rfl)
          (V δ) hvδN
            ((memKpairConst_iff hN 2 0 _ hδN hvδN).mpr ((hhSeq_iff _ _).mpr ⟨hδs, rfl⟩))
          (V (ordSucc δ)) hvδsN
            ((memKpairConst_iff hN 2 0 _ hδsN hvδsN).mpr ((hhSeq_iff _ _).mpr ⟨hδsα, rfl⟩))
          x hxN hxδs hxnotδ t htN ((memKpairVar_iff hN 1 0 8 _ hxN htN).mpr hkxt)
          with ⟨hnotran, u, huN, huC, hFu⟩
        have htA : t ∈ A₀ := by
          rcases hdom (kpair x t) (zf_kpair hN hxN htN) hkxt with ⟨x', _, t', _, _, ht'A, hkp⟩
          have heq := (isKpairPred_iff hN 2 1 0 _ (zf_kpair hN hxN htN)
            (by assumption) (by assumption)).mp hkp
          exact (kpair_inj heq).2 ▸ ht'A
        rcases (hmem_A₀ t).mp htA with ⟨q, hqV, rfl⟩
        rcases (hmem_C₀ u).mp huC with ⟨y, hyV, rfl⟩
        have hqnot : j {q} ∉ (fun z => j {z}) '' {z | z ∈ V δ} := by
          rintro ⟨z, hzδ, hzq⟩
          have hzN := zf_trans hN hvδN hzδ
          refine hnotran ⟨z, hzN, hzδ, (memKpairVar_iff hN 0 1 9 _ hzN htN).mpr ?_⟩
          rw [← hzq]; exact htot_δ z hzδ
        have hiff_s : ∀ s : ZFSet.{u},
            (∃ z : ZFSet.{u}, z ∈ ordSucc y ∧ s = j {z}) ↔
            (s = j {q} ∨ ∃ z : ZFSet.{u}, z ∈ x ∧ s = j {z}) := by
          intro s
          rw [← hF_spec (hsucc_mem y hyV) s]
          by_cases hsN : s ∈ N
          · have hfu := hFu s hsN
            rw [edgePred_iff hN 0 1 _ hsN huN] at hfu
            change (s ∈ A₀ ∧ ({s, j (ordSucc y)} : ZFSet.{u}) ∈ E) ↔ _ at hfu
            rw [hfu]
            refine or_congr_right ⟨?_, ?_⟩
            · rintro ⟨z, hzN, hzx, hkzs'⟩
              have hkzs := (memKpairVar_iff hN 0 1 11 _ hzN hsN).mp hkzs'
              exact ⟨z, hzx, hih_δ z (hxsub hzx) s hsN hkzs⟩
            · rintro ⟨z, hzx, rfl⟩
              have hzN := zf_trans hN hxN hzx
              exact ⟨z, hzN, hzx,
                (memKpairVar_iff hN 0 1 11 _ hzN hsN).mpr (htot_δ z (hxsub hzx))⟩
          · constructor
            · rintro ⟨hsA, _⟩; exact absurd (zf_trans hN hA₀N hsA) hsN
            · rintro (rfl | ⟨z, hzx, rfl⟩)
              · exact absurd htN hsN
              · exact absurd (zf_trans hN hVαN (hsing_in_Vα z (hVδsub (hxsub hzx)))) hsN
        have hqx : q = x :=
          (step_unique hN hVαN hVαT (relHierarchy_trans hN hαOrd hV δ hδs)
            hVδsub hBij hxVα hxsub hxnotδ).2 q y hqV hyV hqnot hiff_s
        rw [hqx]
      intro p
      constructor
      · intro hpg
        have hpN := zf_trans hN hgN hpg
        rcases hdom p hpN hpg with ⟨x, hxN, t, htN, hxβ, _, hkp⟩
        have hpeq : p = kpair x t := (isKpairPred_iff hN 2 1 0 _ hpN hxN htN).mp hkp
        rw [hpeq] at hpg
        exact ⟨x, hxβ, by rw [hpeq, hval β (by simp [ordSucc]) x hxβ t htN hpg]⟩
      · rintro ⟨x, hxβ, rfl⟩
        have hxN := zf_trans hN hvβN hxβ
        rcases htot x hxN hxβ with ⟨t, htN, hkxt'⟩
        have hkxt := (memKpairVar_iff hN 1 0 4 _ hxN htN).mp hkxt'
        rwa [← hval β (by simp [ordSucc]) x hxβ t htN hkxt]
    · intro hex
      have hpair_g : ∀ x t : ZFSet.{u}, kpair x t ∈ g ↔ x ∈ V β ∧ t = j {x} := by
        intro x t; rw [hex]
        exact ⟨by rintro ⟨x', hx', h⟩; rcases kpair_inj h with ⟨rfl, rfl⟩; exact ⟨hx', rfl⟩,
          by rintro ⟨hx, rfl⟩; exact ⟨x, hx, rfl⟩⟩
      have hvβN : V β ∈ N := hV.1 β hβs
      have hVβsub : V β ⊆ Vα := by
        simp only [ordSucc, ZFSet.mem_insert_iff] at hβs
        exact hβs.elim (fun h => h ▸ fun _ hz => hz)
          (relHierarchy_mono hN hαOrd hV α (by simp [ordSucc]) β)
      refine ⟨V β, hvβN,
        (memKpairConst_iff hN 1 0 _ hβN hvβN).mpr ((hhSeq_iff _ _).mpr ⟨hβs, rfl⟩),
        ?_, ?_, ?_⟩
      · intro p hpN hpg
        rcases (hex p).mp hpg with ⟨x, hxβ, hpeq⟩
        have hxN := zf_trans hN hvβN hxβ
        have htA : j {x} ∈ A₀ := (hmem_A₀ _).mpr ⟨x, hVβsub hxβ, rfl⟩
        have htN := zf_trans hN hA₀N htA
        exact ⟨x, hxN, j {x}, htN, hxβ, htA, (isKpairPred_iff hN 2 1 0 _ hpN hxN htN).mpr hpeq⟩
      · intro x hxN hxβ
        have htN := zf_trans hN hVαN (hsing_in_Vα x (hVβsub hxβ))
        exact ⟨j {x}, htN,
          (memKpairVar_iff hN 1 0 4 _ hxN htN).mpr ((hpair_g x _).mpr ⟨hxβ, rfl⟩)⟩
      · intro δ hδN hδβ δs hδsN hsp vδ hvδN hkvδ vδs hvδsN hkvδs x hxN hxδs hxnotδ t htN hkxt'
        have hδseq : δs = ordSucc δ := (isSuccPred_iff hN 1 0 _ hδN hδsN).mp hsp
        subst hδseq
        rcases (hhSeq_iff δ vδ).mp ((memKpairConst_iff hN 2 0 _ hδN hvδN).mp hkvδ)
          with ⟨hδs, rfl⟩
        rcases (hhSeq_iff (ordSucc δ) vδs).mp
          ((memKpairConst_iff hN 2 0 _ hδsN hvδsN).mp hkvδs) with ⟨_, rfl⟩
        rcases (hpair_g x t).mp ((memKpairVar_iff hN 1 0 8 _ hxN htN).mp hkxt')
          with ⟨hxβ, rfl⟩
        have hxVα : x ∈ Vα := hVβsub hxβ
        have hδα : δ ∈ α := mem_alpha_of_succ_le hαOrd hβs hδβ
        have hVδsub : V δ ⊆ Vα :=
          relHierarchy_mono hN hαOrd hV α (by simp [ordSucc]) δ hδα
        have hxsub : x ⊆ V δ := by
          rw [hV.2.2.1 δ hδα] at hxδs; exact (mem_relPow.mp hxδs).2
        rcases (step_unique hN hVαN hVαT (relHierarchy_trans hN hαOrd hV δ hδs)
          hVδsub hBij hxVα hxsub hxnotδ).1 with ⟨hnotimg, hsucc_iff⟩
        refine ⟨?_, ?_⟩
        · rintro ⟨y, hyN, hyδ, hkyt'⟩
          rcases (hpair_g y (j {x})).mp ((memKpairVar_iff hN 0 1 9 _ hyN htN).mp hkyt')
            with ⟨_, heq⟩
          exact hnotimg ⟨y, hyδ, heq.symm⟩
        · have huC : j (ordSucc x) ∈ C₀ := (hmem_C₀ _).mpr ⟨x, hxVα, rfl⟩
          have huN := zf_trans hN hC₀N huC
          refine ⟨j (ordSucc x), huN, huC, fun s hsN => ?_⟩
          rw [edgePred_iff hN 0 1 _ hsN huN]
          change (s ∈ A₀ ∧ ({s, j (ordSucc x)} : ZFSet.{u}) ∈ E) ↔ _
          rw [hF_spec (hsucc_mem x hxVα) s, hsucc_iff s]
          refine or_congr_right ⟨?_, ?_⟩
          · rintro ⟨z, hzx, rfl⟩
            have hzN := zf_trans hN hxN hzx
            have hzβ : z ∈ V β := relHierarchy_mono hN hαOrd hV β hβs δ hδβ (hxsub hzx)
            exact ⟨z, hzN, hzx,
              (memKpairVar_iff hN 0 1 11 _ hzN hsN).mpr ((hpair_g z _).mpr ⟨hzβ, rfl⟩)⟩
          · rintro ⟨z, hzN, hzx, hkzs'⟩
            rcases (hpair_g z s).mp ((memKpairVar_iff hN 0 1 11 _ hzN hsN).mp hkzs')
              with ⟨_, rfl⟩
            exact ⟨z, hzx, rfl⟩

  -- Step 5: Construct `g_β ∈ N` with `IsExactSigma V j β g_β` by recursion on `β ≤ α`.
  have hex_sigma : ∀ β : ZFSet.{u}, β ∈ ordSucc α → ∃ g ∈ N, IsExactSigma V j β g := by
    intro β
    refine ZFSet.mem_wf.induction
      (C := fun β => β ∈ ordSucc α → ∃ g ∈ N, IsExactSigma V j β g)
      β fun β ih hβs => ?_
    have hβN : β ∈ N := zf_trans hN hαsN hβs
    rcases ord_cases (isOrdinal_of_mem hαs hβs) with rfl | ⟨δ, hδβ, hβeq⟩ | hlim
    · refine ⟨∅, zf_empty hN, fun p => ?_⟩
      rw [hV.2.1]; simp
    · have hδs : δ ∈ ordSucc α := hαs.1 β hβs δ hδβ
      have hδα : δ ∈ α := mem_alpha_of_succ_le hαOrd hβs hδβ
      rcases ih δ hδβ hδs with ⟨gδ, hgδN, hgδ⟩
      have hpair_δ : ∀ x t : ZFSet.{u}, kpair x t ∈ gδ ↔ x ∈ V δ ∧ t = j {x} := by
        intro x t; rw [hgδ]
        exact ⟨by rintro ⟨x', hx', h⟩; rcases kpair_inj h with ⟨rfl, rfl⟩; exact ⟨hx', rfl⟩,
          by rintro ⟨hx, rfl⟩; exact ⟨x, hx, rfl⟩⟩
      have hvβN : V β ∈ N := hV.1 β hβs
      have hvδN : V δ ∈ N := hV.1 δ hδs
      rcases zf_kprod hN hvβN hA₀N with ⟨prod, hprodN, hprod⟩
      let StepQ : ZFSet.{u} → Prop := fun p =>
        ∃ x ∈ N, ∃ t ∈ N, p = kpair x t ∧ x ∉ V δ ∧
          (¬ ∃ y ∈ N, y ∈ V δ ∧ kpair y t ∈ gδ) ∧
          (∃ u ∈ N, u ∈ C₀ ∧ ∀ s ∈ N,
            (s ∈ A₀ ∧ ({s, u} : ZFSet.{u}) ∈ E) ↔
            (s = t ∨ ∃ z ∈ N, z ∈ x ∧ kpair z s ∈ gδ))
      let StepP : (Fin 1 → ZFSet.{u}) → Prop := fun env =>
        ∃ x ∈ N, ∃ t ∈ N,
          IsKpairPred N 2 1 0 (Fin.cons t (Fin.cons x env)) ∧
          ¬ x ∈ V δ ∧
          (¬ ∃ y ∈ N, y ∈ V δ ∧
            MemKpairConst N gδ 0 1 (Fin.cons y (Fin.cons t (Fin.cons x env)))) ∧
          (∃ u ∈ N, u ∈ C₀ ∧ ∀ s ∈ N,
            (s ∈ A₀ ∧ EdgePred N E 0 1 (Fin.cons s (Fin.cons u (Fin.cons t (Fin.cons x env))))) ↔
            (s = t ∨ ∃ z ∈ N, z ∈ x ∧ MemKpairConst N gδ 0 1
              (Fin.cons z (Fin.cons s (Fin.cons u (Fin.cons t (Fin.cons x env)))))))
      have hStepDef : IsDef N StepP :=
        isDef_ex (isDef_ex (isDef_and (isDef_isKpair N 2 1 0)
          (isDef_and (isDef_not (isDef_mem_const N 1 hvδN))
            (isDef_and
              (isDef_not (isDef_ex (isDef_and (isDef_mem_const N 0 hvδN)
                (isDef_memKpairConst hgδN 0 1))))
              (isDef_ex (isDef_and (isDef_mem_const N 0 hC₀N)
                (isDef_all (isDef_iff
                  (isDef_and (isDef_mem_const N 0 hA₀N) (isDef_edge hEN 0 1))
                  (isDef_or (isDef_eq N 0 2)
                    (isDef_ex (isDef_and (isDef_mem N 0 4)
                      (isDef_memKpairConst hgδN 0 1))))))))))))
      let gstep : ZFSet.{u} := ZFSet.sep StepQ prod
      have hgstepN : gstep ∈ N := zf_sep hN hprodN hStepDef fun p hpN => by
        simp only [StepP, StepQ]
        refine exists_congr fun x => and_congr_right fun hxN =>
          exists_congr fun t => and_congr_right fun htN =>
            and_congr (isKpairPred_iff hN 2 1 0 _ hpN hxN htN)
              (and_congr_right fun _ => and_congr
                (not_congr (exists_congr fun y => and_congr_right fun hyN =>
                  and_congr_right fun _ => memKpairConst_iff hN 0 1 _ hyN htN))
                (exists_congr fun u => and_congr_right fun huN => and_congr_right fun _ =>
                  forall_congr' fun s => imp_congr_right fun hsN =>
                    iff_congr (and_congr_right fun _ => edgePred_iff hN 0 1 _ hsN huN)
                      (or_congr_right (exists_congr fun z => and_congr_right fun hzN =>
                        and_congr_right fun _ => memKpairConst_iff hN 0 1 _ hzN hsN))))
      have hVβsub : V β ⊆ Vα := by
        simp only [ordSucc, ZFSet.mem_insert_iff] at hβs
        exact hβs.elim (fun h => h ▸ fun _ hz => hz)
          (relHierarchy_mono hN hαOrd hV α (by simp [ordSucc]) β)
      have hVδsub : V δ ⊆ Vα :=
        relHierarchy_mono hN hαOrd hV α (by simp [ordSucc]) δ hδα
      refine ⟨gδ ∪ gstep, zf_union hN hgδN hgstepN, fun p => ?_⟩
      rw [ZFSet.mem_union, hgδ p]
      constructor
      · rintro (⟨x, hxδ, rfl⟩ | hps)
        · exact ⟨x, relHierarchy_mono hN hαOrd hV β hβs δ hδβ hxδ, rfl⟩
        · simp only [gstep, ZFSet.mem_sep] at hps
          rcases hps with ⟨hpP, x, hxN, t, htN, rfl, hxnotδ, hnotran, u, _, huC, hFu⟩
          rcases (hprod _).mp hpP with ⟨x', hx'β, t', ht'A, heq⟩
          rcases kpair_inj heq with ⟨hxx, htt⟩
          rw [← hxx] at hx'β; rw [← htt] at ht'A
          have hxsub : x ⊆ V δ := by
            rw [hβeq, hV.2.2.1 δ hδα] at hx'β; exact (mem_relPow.mp hx'β).2
          rcases (hmem_A₀ t).mp ht'A with ⟨q, hqV, hqt⟩
          rw [hqt] at htN hnotran hFu ⊢
          rcases (hmem_C₀ u).mp huC with ⟨y, hyV, rfl⟩
          have hqnot : j {q} ∉ (fun z => j {z}) '' {z | z ∈ V δ} := by
            rintro ⟨z, hzδ, hzq⟩
            refine hnotran ⟨z, zf_trans hN hvδN hzδ, hzδ, ?_⟩
            rw [← hzq]; exact (hpair_δ z _).mpr ⟨hzδ, rfl⟩
          have hiff_s : ∀ s : ZFSet.{u},
              (∃ z : ZFSet.{u}, z ∈ ordSucc y ∧ s = j {z}) ↔
              (s = j {q} ∨ ∃ z : ZFSet.{u}, z ∈ x ∧ s = j {z}) := fun s => by
            rw [← hF_spec (hsucc_mem y hyV) s]
            by_cases hsN : s ∈ N
            · rw [hFu s hsN]
              refine or_congr_right ⟨?_, ?_⟩
              · rintro ⟨z, _, hzx, hkzs⟩
                exact ⟨z, hzx, ((hpair_δ z s).mp hkzs).2⟩
              · rintro ⟨z, hzx, rfl⟩
                exact ⟨z, zf_trans hN hxN hzx, hzx, (hpair_δ z _).mpr ⟨hxsub hzx, rfl⟩⟩
            · exact ⟨fun ⟨hsA, _⟩ => absurd (zf_trans hN hA₀N hsA) hsN,
                fun h => h.elim (fun h => absurd (h ▸ htN) hsN)
                  (fun ⟨z, hzx, h⟩ => absurd
                    (h ▸ zf_trans hN hVαN (hsing_in_Vα z (hVδsub (hxsub hzx)))) hsN)⟩
          have hqx := (step_unique hN hVαN hVαT (relHierarchy_trans hN hαOrd hV δ hδs)
            hVδsub hBij (hVβsub hx'β) hxsub hxnotδ).2 q y hqV hyV hqnot hiff_s
          exact ⟨x, hx'β, hqx ▸ rfl⟩
      · rintro ⟨x, hxβ, rfl⟩
        by_cases hxδ : x ∈ V δ
        · exact Or.inl ⟨x, hxδ, rfl⟩
        · refine Or.inr (ZFSet.mem_sep.mpr ⟨?_, ?_⟩)
          · exact (hprod _).mpr ⟨x, hxβ, j {x}, (hmem_A₀ _).mpr ⟨x, hVβsub hxβ, rfl⟩, rfl⟩
          · have hxN := zf_trans hN hvβN hxβ
            have htN := zf_trans hN hVαN (hsing_in_Vα x (hVβsub hxβ))
            have hxsub : x ⊆ V δ := by
              rw [hβeq, hV.2.2.1 δ hδα] at hxβ; exact (mem_relPow.mp hxβ).2
            rcases (step_unique hN hVαN hVαT (relHierarchy_trans hN hαOrd hV δ hδs)
              hVδsub hBij (hVβsub hxβ) hxsub hxδ).1 with ⟨hnotimg, hsucc_iff⟩
            have huC : j (ordSucc x) ∈ C₀ := (hmem_C₀ _).mpr ⟨x, hVβsub hxβ, rfl⟩
            refine ⟨x, hxN, j {x}, htN, rfl, hxδ, ?_,
              j (ordSucc x), zf_trans hN hC₀N huC, huC, fun s _ => ?_⟩
            · rintro ⟨y, _, hyδ, hky⟩
              exact hnotimg ⟨y, hyδ, ((hpair_δ y _).mp hky).2.symm⟩
            · rw [hF_spec (hsucc_mem x (hVβsub hxβ)) s, hsucc_iff s]
              refine or_congr_right ⟨?_, ?_⟩
              · rintro ⟨z, hzx, rfl⟩
                exact ⟨z, zf_trans hN hxN hzx, hzx, (hpair_δ z _).mpr ⟨hxsub hzx, rfl⟩⟩
              · rintro ⟨z, _, hzx, hkzs⟩
                exact ⟨z, hzx, ((hpair_δ z s).mp hkzs).2⟩
    · obtain ⟨fam, hfamN, hfam⟩ := zf_repl hN hβN
        (R := fun γ g => SigmaPred N hSeq A₀ C₀ E ![γ, g])
        (isDef_sigmaPred hhSeqN hA₀N hC₀N hEN)
        (fun _ _ _ _ => Iff.rfl)
        (fun γ hγβ g₁ hg₁N g₂ hg₂N h1 h2 => by
          have hγs := hαs.1 β hβs γ hγβ
          have e₁ := (hsigma_iff hγs hg₁N).mp h1
          have e₂ := (hsigma_iff hγs hg₂N).mp h2
          exact ZFSet.ext fun p => (e₁ p).trans (e₂ p).symm)
      refine ⟨fam.sUnion, zf_sUnion hN hfamN, fun p => ?_⟩
      rw [ZFSet.mem_sUnion]
      constructor
      · rintro ⟨gγ, hgγF, hpg⟩
        rcases (hfam gγ).mp hgγF with ⟨hgγN, γ, hγβ, hpred⟩
        rcases ((hsigma_iff (hαs.1 β hβs γ hγβ) hgγN).mp hpred p).mp hpg with ⟨x, hxγ, rfl⟩
        exact ⟨x, (hV.2.2.2 β hβs hlim x).mpr ⟨γ, hγβ, hxγ⟩, rfl⟩
      · rintro ⟨x, hxβ, rfl⟩
        rcases (hV.2.2.2 β hβs hlim x).mp hxβ with ⟨γ, hγβ, hxγ⟩
        have hγs := hαs.1 β hβs γ hγβ
        rcases ih γ hγβ hγs with ⟨gγ, hgγN, he⟩
        exact ⟨gγ, (hfam gγ).mpr ⟨hgγN, γ, hγβ, (hsigma_iff hγs hgγN).mpr he⟩,
          (he _).mpr ⟨x, hxγ, rfl⟩⟩

  -- Step 6: Take `gα ∈ N` (`gα(x) = j {x}` for `x ∈ Vα`) and apply Cantor diagonalization!
  rcases hex_sigma α (by simp [ordSucc]) with ⟨gα, hgαN, hgα⟩
  have hpair_α : ∀ x t : ZFSet.{u}, kpair x t ∈ gα ↔ x ∈ Vα ∧ t = j {x} := by
    intro x t; rw [hgα]
    exact ⟨by rintro ⟨x', hx', h⟩; rcases kpair_inj h with ⟨rfl, rfl⟩; exact ⟨hx', rfl⟩,
      by rintro ⟨hx, rfl⟩; exact ⟨x, hx, rfl⟩⟩
  let DiagQ : ZFSet.{u} → Prop := fun x =>
    ∃ t ∈ N, kpair x t ∈ gα ∧ ({t, x} : ZFSet.{u}) ∉ E
  let DiagP : (Fin 1 → ZFSet.{u}) → Prop := fun env =>
    ∃ t ∈ N, MemKpairConst N gα 1 0 (Fin.cons t env) ∧ ¬ EdgePred N E 0 1 (Fin.cons t env)
  have hDiagDef : IsDef N DiagP :=
    isDef_ex (isDef_and (isDef_memKpairConst hgαN 1 0) (isDef_not (isDef_edge hEN 0 1)))
  let D : ZFSet.{u} := ZFSet.sep DiagQ Vα
  have hDN : D ∈ N := zf_sep hN hVαN hDiagDef fun x hxN =>
    exists_congr fun t => and_congr_right fun htN =>
      and_congr (memKpairConst_iff hN 1 0 _ hxN htN)
        (not_congr (edgePred_iff hN 0 1 _ htN hxN))
  have hD1 : D ∈ Vα1 := mem_relPow.mpr ⟨hDN, fun x hx => (ZFSet.mem_sep.mp hx).1⟩
  let w : ZFSet.{u} := j D
  have hwV : w ∈ Vα := hBij.mapsTo hD1
  have hw_iff : w ∈ D ↔ ¬ w ∈ D := by
    constructor
    · intro hwD0
      rcases (ZFSet.mem_sep.mp hwD0).2 with ⟨t, _, hkwt, hnotE⟩
      rw [((hpair_α w t).mp hkwt).2] at hnotE
      intro hwD
      exact hnotE ((hedge (hsing_mem w hwV) hD1).mpr ⟨w, by simp, hwD⟩)
    · intro hnotD
      refine ZFSet.mem_sep.mpr ⟨hwV, j {w}, zf_trans hN hVαN (hsing_in_Vα w hwV),
        (hpair_α w _).mpr ⟨hwV, rfl⟩, fun hmemE => ?_⟩
      rcases (hedge (hsing_mem w hwV) hD1).mp hmemE with ⟨z, hzw, hzD⟩
      rw [ZFSet.mem_singleton.mp hzw] at hzD
      exact hnotD hzD
  by_cases hw : w ∈ D
  · exact hw_iff.mp hw hw
  · exact hw (hw_iff.mpr hw)

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_430262.main.{u}) := by
  rintro ⟨_, α, _, P, _, _, G, j', _, _, _, _, hExt, hPair⟩
  exact no_intersection_pair_set hExt hPair

end Mo430262Proof

/-- Disproof of MO 430262: no forcing extension of a countable transitive model of `ZF + j + α`
(indeed no transitive model of `ZF + j + α` for any ordinal `α`) contains the intersection-pair
class `{{j(a), j(b)} | a, b ∈ V_{α+1} ∧ a ∩ b ≠ ∅}` as a set. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430262.main) :=
  Mo430262Proof.disproof_aux
