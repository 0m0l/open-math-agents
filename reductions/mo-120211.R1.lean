import OMAStatements.S_mo_120211

open Set Function OMA.S_mo_120211
open scoped BigOperators Classical

namespace OMA.R_mo_120211_R1

def H1 : Prop :=
  let IsSub := fun {m n : ℕ} (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) =>
    ∃ (φ : Fin m ↪ Fin n) (P : Edge H → List (Fin n)),
      (∀ e, (P e).IsChain G.Adj ∧ (P e).Nodup ∧ (P e).head? = some (φ e.1.1) ∧ (P e).getLast? = some (φ e.1.2)) ∧
      (∀ e, ∀ v ∈ (P e).tail.dropLast, v ∉ range φ) ∧
      ∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (P e₁).tail.dropLast.toFinset (P e₂).tail.dropLast.toFinset
  let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun u v => u.1 < 3 ∧ 3 ≤ v.1
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (Planar G ∨
      ∃ (k : ℕ) (b : Fin k → Edge G → ZMod 2),
        (∀ i, IsFlow (b i)) ∧
        (∀ x, IsFlow x → ∃! c : Fin k → ZMod 2, ∀ e, x e = ∑ i, c i * b i e) ∧
        ∀ e, Nat.card {i : Fin k // b i e ≠ 0} ≤ 2) →
    ¬ (IsSub (⊤ : SimpleGraph (Fin 5)) G ∨ IsSub K33 G)

def H2 : Prop :=
  let IsSub := fun {m n : ℕ} (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) =>
    ∃ (φ : Fin m ↪ Fin n) (P : Edge H → List (Fin n)),
      (∀ e, (P e).IsChain G.Adj ∧ (P e).Nodup ∧ (P e).head? = some (φ e.1.1) ∧ (P e).getLast? = some (φ e.1.2)) ∧
      (∀ e, ∀ v ∈ (P e).tail.dropLast, v ∉ range φ) ∧
      ∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (P e₁).tail.dropLast.toFinset (P e₂).tail.dropLast.toFinset
  let NoK := fun {n : ℕ} (G : SimpleGraph (Fin n)) =>
    ¬ (IsSub (⊤ : SimpleGraph (Fin 5)) G ∨ IsSub (SimpleGraph.fromRel fun u v : Fin 6 => u.1 < 3 ∧ 3 ≤ v.1) G)
  (∀ m n (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)), IsSub H G → NoK G → NoK H) ∧
  (∀ n (G : SimpleGraph (Fin (n + 1))) (H : SimpleGraph (Fin n)) x y x',
    let s := y.succAbove
    G.Adj x y → s x' = x →
    (∀ a b, H.Adj a b ↔ a ≠ b ∧ (G.Adj (s a) (s b) ∨ (a = x' ∧ G.Adj y (s b)) ∨ (b = x' ∧ G.Adj (s a) y))) →
    NoK G → NoK H) ∧
  (∀ n (G : SimpleGraph (Fin n)) x y (C : List (Fin n)),
    NoK G → G.Adj x y → 3 ≤ C.length → C.Nodup →
    (∀ (i : Fin C.length) h, G.Adj (C.get i) (C.get ⟨(i.1 + 1) % C.length, h⟩)) → x ∉ C → y ∉ C →
    let g := C.get; let d := fun a b : Fin C.length => (b.1 + C.length - a.1) % C.length
    (∀ a b c, a ≠ b → b ≠ c → a ≠ c → G.Adj x (g a) → G.Adj x (g b) → G.Adj x (g c) →
      G.Adj y (g a) → G.Adj y (g b) → ¬ G.Adj y (g c)) ∧
    (∀ a b c e, 0 < d a b → d a b < d a c → d a c < d a e →
      G.Adj x (g a) → G.Adj x (g c) → G.Adj y (g b) → ¬ G.Adj y (g e)))

def H3 : Prop :=
  let SG := fun m => SimpleGraph (Fin m)
  let Δc : Set Point := {q | 0 ≤ q.2 ∧ q.2 ≤ 1 - |q.1|}
  let Δo : Set Point := {q | 0 < q.2 ∧ q.2 < 1 - |q.1|}
  let Δu : Set Point := {q | 0 < q.2 ∧ q.2 ≤ 1 - |q.1|}
  let ic := Icc (0:ℝ) 1; let io := Ioo (0:ℝ) 1
  ∀ P : ∀ {n}, SG n → Prop,
  (∀ n (G : SG (n+1)) (H : SG n) x y x', let s := y.succAbove; let A := G.Adj
   A x y → s x' = x → (∀ a b, H.Adj a b ↔ a ≠ b ∧ (A (s a) (s b) ∨ (a=x' ∧ A y (s b)) ∨ (b=x' ∧ A (s a) y))) → P G → P H) →
  (∀ n (G : SG n) x y (C : List (Fin n)), let m := C.length; let A := G.Adj; let g := C.get; let d := fun a b : Fin m => (b.1+m-a.1)%m
   P G → A x y → 3 ≤ m → C.Nodup → (∀ (i : Fin m) h, A (g i) (g ⟨(i.1+1)%m, h⟩)) → x ∉ C → y ∉ C →
   (∀ a b c, a≠b → b≠c → a≠c → A x (g a) → A x (g b) → A x (g c) → A y (g a) → A y (g b) → ¬A y (g c)) ∧
   (∀ a b c e, 0 < d a b → d a b < d a c → d a c < d a e → A x (g a) → A x (g c) → A y (g b) → ¬A y (g e))) →
  ∀ n (G : SG n),
  (4 ≤ n ∧ ∀ a b u v, u≠a → u≠b → v≠a → v≠b → ∃ Q : List (Fin n), Q.IsChain G.Adj ∧ Q.Nodup ∧ Q.head?=some u ∧ Q.getLast?=some v ∧ a ∉ Q ∧ b ∉ Q) →
  P G → ∀ e₀ : Edge G,
  (∃ (v : Fin n → Point) (p : Edge G → ℝ → Point) (fr : (e : Edge G) → e≠e₀ → Point → Point),
   let E := fun e => p e '' io; let U := fun e h => fr e h '' Δu; let R := range v
   Injective v ∧ v e₀.1.1=(-1,0) ∧ v e₀.1.2=(1,0) ∧ (∀ w, w≠e₀.1.1 → w≠e₀.1.2 → v w ∈ Δo) ∧ p e₀=(fun t=>(2*t-1,0)) ∧
   (∀ e, ContinuousOn (p e) ic ∧ InjOn (p e) ic ∧ p e 0=v e.1.1 ∧ p e 1=v e.1.2 ∧ Disjoint (E e) R) ∧
   (∀ e, e≠e₀ → E e ⊆ Δo) ∧ (∀ e f, e≠f → Disjoint (E e) (E f)) ∧
   (∀ e h, ContinuousOn (fr e h) Δc ∧ InjOn (fr e h) Δc ∧ (∀ t ∈ ic, fr e h (2*t-1,0)=p e t) ∧ U e h ⊆ Δo ∧ Disjoint (U e h) R ∧ ∀ f, Disjoint (U e h) (E f)) ∧
   ∀ e he f hf, e≠f → Disjoint (U e he) (U f hf)) ∧
  ∃ (k : ℕ) (b : Fin k → Edge G → ZMod 2), (∀ i, IsFlow (b i)) ∧ (∀ x, IsFlow x → ∃! c : Fin k → ZMod 2, ∀ e, x e=∑ i, c i*b i e) ∧
   (∀ e, Nat.card {i // b i e≠0}≤2) ∧ Nat.card {i // b i e₀≠0}≤1

def H4 : Prop :=
  let Δc : Set Point := {q | 0 ≤ q.2 ∧ q.2 ≤ 1 - |q.1|}
  let Δo : Set Point := {q | 0 < q.2 ∧ q.2 < 1 - |q.1|}
  let Δu : Set Point := {q | 0 < q.2 ∧ q.2 ≤ 1 - |q.1|}
  let ic := Icc (0:ℝ) 1; let io := Ioo (0:ℝ) 1
  ∀ n (G : SimpleGraph (Fin n)),
  (∀ m (H : SimpleGraph (Fin m)),
    (∃ (φ : Fin m ↪ Fin n) (P : Edge H → List (Fin n)),
      (∀ e, (P e).IsChain G.Adj ∧ (P e).Nodup ∧ (P e).head? = some (φ e.1.1) ∧ (P e).getLast? = some (φ e.1.2)) ∧
      (∀ e, ∀ v ∈ (P e).tail.dropLast, v ∉ range φ) ∧ ∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (P e₁).tail.dropLast.toFinset (P e₂).tail.dropLast.toFinset) →
    (4 ≤ m ∧ ∀ a b u v, u ≠ a → u ≠ b → v ≠ a → v ≠ b → ∃ Q : List (Fin m), Q.IsChain H.Adj ∧ Q.Nodup ∧ Q.head? = some u ∧ Q.getLast? = some v ∧ a ∉ Q ∧ b ∉ Q) →
    ∀ e₀ : Edge H,
    (∃ (v : Fin m → Point) (p : Edge H → ℝ → Point) (fr : (e : Edge H) → e ≠ e₀ → Point → Point),
      let E := fun e => p e '' io; let U := fun e h => fr e h '' Δu; let R := range v
      Injective v ∧ v e₀.1.1 = (-1,0) ∧ v e₀.1.2 = (1,0) ∧ (∀ w, w ≠ e₀.1.1 → w ≠ e₀.1.2 → v w ∈ Δo) ∧ p e₀ = (fun t => (2*t-1,0)) ∧
      (∀ e, ContinuousOn (p e) ic ∧ InjOn (p e) ic ∧ p e 0 = v e.1.1 ∧ p e 1 = v e.1.2 ∧ Disjoint (E e) R) ∧
      (∀ e, e ≠ e₀ → E e ⊆ Δo) ∧ (∀ e f, e ≠ f → Disjoint (E e) (E f)) ∧
      (∀ e h, ContinuousOn (fr e h) Δc ∧ InjOn (fr e h) Δc ∧ (∀ t ∈ ic, fr e h (2*t-1,0) = p e t) ∧
        U e h ⊆ Δo ∧ Disjoint (U e h) R ∧ ∀ f, Disjoint (U e h) (E f)) ∧
      ∀ e he f hf, e ≠ f → Disjoint (U e he) (U f hf)) ∧
    ∃ (k : ℕ) (b : Fin k → Edge H → ZMod 2), (∀ i, IsFlow (b i)) ∧ (∀ x, IsFlow x → ∃! c : Fin k → ZMod 2, ∀ e, x e = ∑ i, c i * b i e) ∧
      (∀ e, Nat.card {i // b i e ≠ 0} ≤ 2) ∧ Nat.card {i // b i e₀ ≠ 0} ≤ 1) →
  Planar G ∧ ∃ (k : ℕ) (b : Fin k → Edge G → ZMod 2), (∀ i, IsFlow (b i)) ∧
    (∀ x, IsFlow x → ∃! c : Fin k → ZMod 2, ∀ e, x e = ∑ i, c i * b i e) ∧ ∀ e, Nat.card {i // b i e ≠ 0} ≤ 2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_120211.main := by
  intro h1 h2 h3 h4 n G
  let IsSub := fun {m n : ℕ} (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) =>
    ∃ (φ : Fin m ↪ Fin n) (P : Edge H → List (Fin n)),
      (∀ e, (P e).IsChain G.Adj ∧ (P e).Nodup ∧ (P e).head? = some (φ e.1.1) ∧ (P e).getLast? = some (φ e.1.2)) ∧
      (∀ e, ∀ v ∈ (P e).tail.dropLast, v ∉ range φ) ∧
      ∀ e₁ e₂, e₁ ≠ e₂ → Disjoint (P e₁).tail.dropLast.toFinset (P e₂).tail.dropLast.toFinset
  let NoK := fun {k : ℕ} (K : SimpleGraph (Fin k)) =>
    ¬ (IsSub (⊤ : SimpleGraph (Fin 5)) K ∨ IsSub (SimpleGraph.fromRel fun u v : Fin 6 => u.1 < 3 ∧ 3 ≤ v.1) K)
  constructor
  · intro hPl
    exact (h4 n G fun m H hsub h3c => h3 (@NoK) h2.2.1 h2.2.2 m H h3c (h2.1 m n H G hsub (h1 n G (Or.inl hPl)))).2
  · intro hML
    exact (h4 n G fun m H hsub h3c => h3 (@NoK) h2.2.1 h2.2.2 m H h3c (h2.1 m n H G hsub (h1 n G (Or.inr hML)))).1

end OMA.R_mo_120211_R1
