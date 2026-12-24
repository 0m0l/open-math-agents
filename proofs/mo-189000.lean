import OMAStatements.S_mo_189000

namespace OMA.S_mo_189000.P
open OMA.S_mo_189000

def liftR (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => r n + 1

def ren : (Nat → Nat) → SetForm → SetForm
  | r, .mem i j => .mem (r i) (r j)
  | r, .eq i j => .eq (r i) (r j)
  | _, .bot => .bot
  | r, .imp φ ψ => .imp (ren r φ) (ren r ψ)
  | r, .all φ => .all (ren (liftR r) φ)

theorem extEnv_liftR {α : Type} (ρ : Nat → α) (r : Nat → Nat) (a : α) :
    (fun i => extEnv ρ a (liftR r i)) = extEnv (fun i => ρ (r i)) a := by
  funext i; cases i <;> rfl

theorem sat_ren (M : SetModel) : ∀ (φ : SetForm) (r : Nat → Nat) (ρ : Nat → M.Carrier),
    SatSet M ρ (ren r φ) ↔ SatSet M (fun i => ρ (r i)) φ
  | .mem _ _, _, _ => Iff.rfl
  | .eq _ _, _, _ => Iff.rfl
  | .bot, _, _ => Iff.rfl
  | .imp φ ψ, r, ρ => by
      simp only [ren, SatSet]; rw [sat_ren M φ, sat_ren M ψ]
  | .all φ, r, ρ => by
      simp only [ren, SatSet]
      exact forall_congr' fun a => by rw [sat_ren M φ, extEnv_liftR]

theorem sat_agree (M : SetModel) : ∀ (φ : SetForm) (k : Nat) (ρ σ : Nat → M.Carrier),
    IsClosedAt k φ → (∀ i, i < k → ρ i = σ i) → (SatSet M ρ φ ↔ SatSet M σ φ)
  | .mem i j, k, ρ, σ, hc, h => by
      simp only [SatSet]; rw [h i hc.1, h j hc.2]
  | .eq i j, k, ρ, σ, hc, h => by
      simp only [SatSet]; rw [h i hc.1, h j hc.2]
  | .bot, _, _, _, _, _ => Iff.rfl
  | .imp φ ψ, k, ρ, σ, hc, h => by
      simp only [SatSet]; rw [sat_agree M φ k ρ σ hc.1 h, sat_agree M ψ k ρ σ hc.2 h]
  | .all φ, k, ρ, σ, hc, h => by
      simp only [SatSet]
      exact forall_congr' fun a => sat_agree M φ (k+1) _ _ hc (fun i hi => by
        cases i with
        | zero => rfl
        | succ i => exact h i (by omega))

theorem closed_mono : ∀ (φ : SetForm) (k k' : Nat), IsClosedAt k φ → k ≤ k' → IsClosedAt k' φ
  | .mem i j, k, k', hc, h => by simp only [IsClosedAt] at *; omega
  | .eq i j, k, k', hc, h => by simp only [IsClosedAt] at *; omega
  | .bot, _, _, _, _ => trivial
  | .imp φ ψ, k, k', hc, h => ⟨closed_mono φ k k' hc.1 h, closed_mono ψ k k' hc.2 h⟩
  | .all φ, k, k', hc, h => closed_mono φ (k+1) (k'+1) hc (by omega)

theorem closed_ex : ∀ (φ : SetForm), ∃ k, IsClosedAt k φ
  | .mem i j => ⟨i + j + 1, by simp only [IsClosedAt]; omega⟩
  | .eq i j => ⟨i + j + 1, by simp only [IsClosedAt]; omega⟩
  | .bot => ⟨0, trivial⟩
  | .imp φ ψ => by
      obtain ⟨a, ha⟩ := closed_ex φ
      obtain ⟨b, hb⟩ := closed_ex ψ
      exact ⟨a + b, closed_mono φ a _ ha (by omega), closed_mono ψ b _ hb (by omega)⟩
  | .all φ => by
      obtain ⟨a, ha⟩ := closed_ex φ
      exact ⟨a, closed_mono φ a (a+1) ha (by omega)⟩

/-! derived connectives -/
def fneg (φ : SetForm) : SetForm := .imp φ .bot
def fand (φ ψ : SetForm) : SetForm := fneg (.imp φ (fneg ψ))
def forr (φ ψ : SetForm) : SetForm := .imp (fneg φ) ψ
def fiff (φ ψ : SetForm) : SetForm := fand (.imp φ ψ) (.imp ψ φ)
def fex (φ : SetForm) : SetForm := fneg (.all (fneg φ))

section
variable {M : SetModel}
theorem s_mem (ρ : Nat → M.Carrier) (i j : Nat) : SatSet M ρ (.mem i j) ↔ M.mem (ρ i) (ρ j) := Iff.rfl
theorem s_eq (ρ : Nat → M.Carrier) (i j : Nat) : SatSet M ρ (.eq i j) ↔ ρ i = ρ j := Iff.rfl
theorem s_bot (ρ : Nat → M.Carrier) : SatSet M ρ .bot ↔ False := Iff.rfl
theorem s_imp (ρ : Nat → M.Carrier) (φ ψ : SetForm) : SatSet M ρ (.imp φ ψ) ↔ (SatSet M ρ φ → SatSet M ρ ψ) := Iff.rfl
theorem s_all (ρ : Nat → M.Carrier) (φ : SetForm) : SatSet M ρ (.all φ) ↔ ∀ a, SatSet M (extEnv ρ a) φ := Iff.rfl
theorem s_neg (ρ : Nat → M.Carrier) (φ : SetForm) : SatSet M ρ (fneg φ) ↔ ¬ SatSet M ρ φ := Iff.rfl
theorem s_and (ρ : Nat → M.Carrier) (φ ψ : SetForm) : SatSet M ρ (fand φ ψ) ↔ (SatSet M ρ φ ∧ SatSet M ρ ψ) := by
  show ¬ (SatSet M ρ φ → ¬ SatSet M ρ ψ) ↔ _
  exact ⟨fun h => ⟨Classical.byContradiction fun h1 => h fun h2 => absurd h2 h1,
    Classical.byContradiction fun h1 => h fun _ => h1⟩, fun ⟨h1, h2⟩ h => h h1 h2⟩
theorem s_or (ρ : Nat → M.Carrier) (φ ψ : SetForm) : SatSet M ρ (forr φ ψ) ↔ (SatSet M ρ φ ∨ SatSet M ρ ψ) := by
  show (¬ SatSet M ρ φ → SatSet M ρ ψ) ↔ _
  exact ⟨fun h => (Classical.em (SatSet M ρ φ)).elim Or.inl (fun h1 => Or.inr (h h1)),
    fun h h1 => h.elim (fun h2 => absurd h2 h1) id⟩
theorem s_iff (ρ : Nat → M.Carrier) (φ ψ : SetForm) : SatSet M ρ (fiff φ ψ) ↔ (SatSet M ρ φ ↔ SatSet M ρ ψ) := by
  rw [fiff, s_and]; exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun h => ⟨h.1, h.2⟩⟩
theorem s_ex (ρ : Nat → M.Carrier) (φ : SetForm) : SatSet M ρ (fex φ) ↔ ∃ a, SatSet M (extEnv ρ a) φ := by
  show ¬ (∀ a, ¬ SatSet M (extEnv ρ a) φ) ↔ _
  exact ⟨fun h => Classical.byContradiction fun h1 => h fun a ha => h1 ⟨a, ha⟩,
    fun ⟨a, ha⟩ h => h a ha⟩
theorem e0 {α : Type} (ρ : Nat → α) (a : α) : extEnv ρ a 0 = a := rfl
theorem eS {α : Type} (ρ : Nat → α) (a : α) (n : Nat) : extEnv ρ a (n+1) = ρ n := rfl
end

/-! universal closure -/
def allN : Nat → SetForm → SetForm
  | 0, φ => φ
  | k+1, φ => allN k (.all φ)

def prep {α : Type} (k : Nat) (τ σ : Nat → α) : Nat → α := fun i => if i < k then τ i else σ (i - k)

theorem sat_allN_of (M : SetModel) : ∀ (k : Nat) (φ : SetForm), (∀ ρ, SatSet M ρ φ) → ∀ σ, SatSet M σ (allN k φ)
  | 0, _, h, σ => h σ
  | k+1, φ, h, σ => sat_allN_of M k (.all φ) (fun _ _ => h _) σ

theorem sat_allN_inst (M : SetModel) : ∀ (k : Nat) (φ : SetForm) (σ τ : Nat → M.Carrier),
    SatSet M σ (allN k φ) → SatSet M (prep k τ σ) φ
  | 0, φ, σ, τ, h => by
      have : prep 0 τ σ = σ := by funext i; simp [prep, e0, eS]
      rw [this]; exact h
  | k+1, φ, σ, τ, h => by
      have h1 := sat_allN_inst M k (.all φ) σ (fun i => τ (i+1)) h (τ 0)
      have : extEnv (prep k (fun i => τ (i+1)) σ) (τ 0) = prep (k+1) τ σ := by
        funext i
        cases i with
        | zero => simp [prep, e0, eS]
        | succ i =>
          by_cases hi : i < k
          · simp [prep, hi, e0, eS]
          · have : ¬ (i + 1 < k + 1) := by omega
            simp [prep, hi, this, e0, eS]
      rw [this] at h1; exact h1

theorem transfer {M N : SetModel} {emb : M.Carrier → N.Carrier} (he : IsElemEmb M N emb)
    (m0 : M.Carrier) (φ : SetForm) (hM : ∀ ρ, SatSet M ρ φ) : ∀ ρ, SatSet N ρ φ := by
  obtain ⟨k, hk⟩ := closed_ex φ
  intro ρ
  have h1 := (he (allN k φ) (fun _ => m0)).1 (sat_allN_of M k φ hM _)
  have h2 := sat_allN_inst N k φ _ ρ h1
  exact (sat_agree N φ k _ _ hk (fun i hi => by simp [prep, hi])).1 h2

end OMA.S_mo_189000.P

namespace OMA.S_mo_189000.P
open OMA.S_mo_189000

/-! ordinal formulas -/
def transF : SetForm := .all (.all (.imp (.mem 0 1) (.imp (.mem 1 2) (.mem 0 2))))
def isOrdF : SetForm := fand transF (.all (.imp (.mem 0 1) transF))
def isOrdAt (a : Nat) : SetForm := ren (fun _ => a) isOrdF

section
variable {M : SetModel}
theorem s_trans (ρ : Nat → M.Carrier) : SatSet M ρ transF ↔ IsTransitive M (ρ 0) := by
  simp only [transF, s_all, s_imp, s_mem, e0, eS]; exact Iff.rfl
theorem s_isOrd (ρ : Nat → M.Carrier) : SatSet M ρ isOrdF ↔ IsOrd M (ρ 0) := by
  simp only [isOrdF, s_and, s_trans, s_all, s_imp, s_mem, e0, eS]; exact Iff.rfl
theorem s_isOrdAt (ρ : Nat → M.Carrier) (a : Nat) : SatSet M ρ (isOrdAt a) ↔ IsOrd M (ρ a) := by
  rw [isOrdAt, sat_ren, s_isOrd]
end

theorem ord_mem {M : SetModel} {α β : M.Carrier} (h : IsOrd M α) (hb : M.mem β α) : IsOrd M β :=
  ⟨h.2 β hb, fun γ hg => h.2 γ (h.1 β γ hg hb)⟩

theorem not_mem_self {M : SetModel} (hM : ZFBaseModel M) (x : M.Carrier) : ¬ M.mem x x := by
  intro hx
  obtain ⟨m, hm1, hm2⟩ := hM.found (.eq 0 1) (fun _ => x) ⟨x, rfl⟩
  have hm : m = x := hm1
  subst hm
  exact hm2 m hx rfl

theorem part1 (M : SetModel) (hM : ZFBaseModel M) :
    (¬ ∃ κ : M.Carrier, IsOrd M κ ∧ ∀ α : M.Carrier, IsOrd M α → M.mem α κ) ∧
    (¬ ∃ u : M.Carrier, ∀ α : M.Carrier, IsOrd M α → M.mem α u) := by
  refine ⟨fun ⟨κ, hk, h⟩ => not_mem_self hM κ (h κ hk), fun ⟨u, hu⟩ => ?_⟩
  obtain ⟨s, hs⟩ := hM.sep isOrdF (fun _ => u) u
  have hs' : ∀ z, M.mem z s ↔ M.mem z u ∧ IsOrd M z := fun z => by
    rw [hs z, s_isOrd]; exact Iff.rfl
  have hso : IsOrd M s := by
    refine ⟨fun y z hz hy => ?_, fun β hb => ((hs' β).1 hb).2.1⟩
    have hyo := ((hs' y).1 hy).2
    have hzo := ord_mem hyo hz
    exact (hs' z).2 ⟨hu z hzo, hzo⟩
  exact not_mem_self hM s ((hs' s).2 ⟨hu s hso, hso⟩)

/-! ZFBaseModel transfer along elementary embeddings -/
def sepF (φ : SetForm) : SetForm :=
  .all (fex (.all (fiff (.mem 0 1) (fand (.mem 0 2) (ren (liftR (· + 2)) φ)))))
def collF (φ : SetForm) : SetForm :=
  .all (.imp (.all (.imp (.mem 0 1) (fex (ren (liftR (liftR (· + 1))) φ))))
    (fex (.all (.imp (.mem 0 2) (fex (fand (.mem 0 2) (ren (liftR (liftR (· + 2))) φ)))))))
def foundF (φ : SetForm) : SetForm :=
  .imp (fex φ) (fex (fand φ (.all (.imp (.mem 0 1) (fneg (ren (liftR (· + 1)) φ))))))

section
variable {M : SetModel}
theorem env_a {α : Type} (ρ : Nat → α) (a s z : α) :
    (fun i => extEnv (extEnv (extEnv ρ a) s) z (liftR (· + 2) i)) = extEnv ρ z := by
  funext i; cases i <;> rfl
theorem env_b {α : Type} (ρ : Nat → α) (a x y : α) :
    (fun i => extEnv (extEnv (extEnv ρ a) x) y (liftR (liftR (· + 1)) i)) = extEnv (extEnv ρ x) y := by
  funext i; cases i with
  | zero => rfl
  | succ i => cases i <;> rfl
theorem env_c {α : Type} (ρ : Nat → α) (a b x y : α) :
    (fun i => extEnv (extEnv (extEnv (extEnv ρ a) b) x) y (liftR (liftR (· + 2)) i)) = extEnv (extEnv ρ x) y := by
  funext i; cases i with
  | zero => rfl
  | succ i => cases i <;> rfl
theorem env_d {α : Type} (ρ : Nat → α) (m z : α) :
    (fun i => extEnv (extEnv ρ m) z (liftR (· + 1) i)) = extEnv ρ z := by
  funext i; cases i <;> rfl

theorem s_sepF (ρ : Nat → M.Carrier) (φ : SetForm) : SatSet M ρ (sepF φ) ↔
    ∀ a, ∃ s, ∀ z, M.mem z s ↔ M.mem z a ∧ SatSet M (extEnv ρ z) φ := by
  simp only [sepF, s_all, s_ex, s_iff, s_and, s_mem, e0, eS, sat_ren, env_a]
theorem s_collF (ρ : Nat → M.Carrier) (φ : SetForm) : SatSet M ρ (collF φ) ↔
    ∀ a, (∀ x, M.mem x a → ∃ y, SatSet M (extEnv (extEnv ρ x) y) φ) →
      ∃ b, ∀ x, M.mem x a → ∃ y, M.mem y b ∧ SatSet M (extEnv (extEnv ρ x) y) φ := by
  simp only [collF, s_all, s_imp, s_ex, s_and, s_mem, e0, eS, sat_ren, env_b, env_c]
theorem s_foundF (ρ : Nat → M.Carrier) (φ : SetForm) : SatSet M ρ (foundF φ) ↔
    ((∃ x, SatSet M (extEnv ρ x) φ) →
      ∃ m, SatSet M (extEnv ρ m) φ ∧ ∀ z, M.mem z m → ¬ SatSet M (extEnv ρ z) φ) := by
  simp only [foundF, s_all, s_imp, s_ex, s_and, s_neg, s_mem, e0, eS, sat_ren, env_d]
end

def extF : SetForm := .all (.all (.imp (.all (fiff (.mem 0 2) (.mem 0 1))) (.eq 1 0)))
def emptyF : SetForm := fex (.all (fneg (.mem 0 1)))
def pairF : SetForm := .all (.all (fex (.all (fiff (.mem 0 1) (forr (.eq 0 3) (.eq 0 2))))))
def unionF : SetForm := .all (fex (.all (fiff (.mem 0 1) (fex (fand (.mem 0 3) (.mem 1 0))))))
def powF : SetForm := .all (fex (.all (fiff (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 3))))))

theorem zf_transfer {M N : SetModel} {emb : M.Carrier → N.Carrier} (hM : ZFBaseModel M)
    (he : IsElemEmb M N emb) : ZFBaseModel N := by
  obtain ⟨m0, _⟩ := hM.empty
  have tr := transfer he m0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := tr extF (fun ρ => by
      simp only [extF, s_all, s_imp, s_iff, s_mem, s_eq, e0, eS]
      exact fun a b h => hM.ext a b h) (fun _ => emb m0)
    simp only [extF, s_all, s_imp, s_iff, s_mem, s_eq, e0, eS] at this
    exact fun x y h => this x y h
  · have := tr emptyF (fun ρ => by
      simp only [emptyF, s_all, s_ex, s_neg, s_mem, e0, eS]; exact hM.empty) (fun _ => emb m0)
    simpa only [emptyF, s_all, s_ex, s_neg, s_mem, e0, eS] using this
  · have := tr pairF (fun ρ => by
      simp only [pairF, s_all, s_ex, s_iff, s_or, s_mem, s_eq, e0, eS]
      exact fun a b => hM.pair a b) (fun _ => emb m0)
    simp only [pairF, s_all, s_ex, s_iff, s_or, s_mem, s_eq, e0, eS] at this
    exact fun x y => this x y
  · have := tr unionF (fun ρ => by
      simp only [unionF, s_all, s_ex, s_iff, s_and, s_mem, e0, eS]; exact hM.union) (fun _ => emb m0)
    simpa only [unionF, s_all, s_ex, s_iff, s_and, s_mem, e0, eS] using this
  · have := tr powF (fun ρ => by
      simp only [powF, s_all, s_imp, s_ex, s_iff, s_mem, e0, eS]; exact hM.powerset) (fun _ => emb m0)
    simpa only [powF, s_all, s_imp, s_ex, s_iff, s_mem, e0, eS] using this
  · intro φ ρ a
    exact (s_sepF ρ φ).1 (tr (sepF φ) (fun ρ' => (s_sepF ρ' φ).2 (hM.sep φ ρ')) ρ) a
  · intro φ ρ a
    exact (s_collF ρ φ).1 (tr (collF φ) (fun ρ' => (s_collF ρ' φ).2 (hM.coll φ ρ')) ρ) a
  · intro φ ρ
    exact (s_foundF ρ φ).1 (tr (foundF φ) (fun ρ' => (s_foundF ρ' φ).2 (hM.found φ ρ')) ρ)

end OMA.S_mo_189000.P

namespace OMA.S_mo_189000.P
open OMA.S_mo_189000

theorem foholds_iff {M N : SetModel} {emb : M.Carrier → N.Carrier} (he : IsElemEmb M N emb)
    (m0 : M.Carrier) (φ : SetForm) (hc : IsClosedAt 0 φ) : FOHolds M φ ↔ FOHolds N φ := by
  constructor
  · intro h ρ
    have := (he φ (fun _ => m0)).1 (h _)
    exact (sat_agree N φ 0 _ _ hc (fun i hi => absurd hi (Nat.not_lt_zero i))).1 this
  · intro h ρ
    have := (he φ (fun _ => m0)).2 (h _)
    exact (sat_agree M φ 0 _ _ hc (fun i hi => absurd hi (Nat.not_lt_zero i))).1 this

def kpF (p x y : Nat) : SetForm :=
  fex (fex (fand (.all (fiff (.mem 0 2) (.eq 0 (x+3))))
    (fand (.all (fiff (.mem 0 1) (forr (.eq 0 (x+3)) (.eq 0 (y+3)))))
      (.all (fiff (.mem 0 (p+3)) (forr (.eq 0 2) (.eq 0 1)))))))
def kpmF (f x y : Nat) : SetForm := fex (fand (.mem 0 (f+1)) (kpF 0 (x+1) (y+1)))

section
variable {M : SetModel}
theorem s_kpF (ρ : Nat → M.Carrier) (p x y : Nat) :
    SatSet M ρ (kpF p x y) ↔ IsKPair M (ρ p) (ρ x) (ρ y) := by
  simp only [kpF, s_ex, s_and, s_all, s_iff, s_or, s_mem, s_eq, e0, eS, IsKPair]
theorem s_kpmF (ρ : Nat → M.Carrier) (f x y : Nat) :
    SatSet M ρ (kpmF f x y) ↔ IsKPairMem M (ρ f) (ρ x) (ρ y) := by
  simp only [kpmF, s_ex, s_and, s_mem, s_kpF, e0, eS, IsKPairMem]
end

def vaF (a f : Nat) : SetForm :=
  fand (isOrdAt a) (fand
    (.all (.imp (.mem 0 (f+1)) (fex (fex (fand (.mem 1 (a+3)) (kpF 2 1 0))))))
    (fand (.all (.imp (.mem 0 (a+1)) (fex (kpmF (f+2) 1 0))))
    (fand (.all (.all (.all (.imp (kpmF (f+3) 2 1) (.imp (kpmF (f+3) 2 0) (.eq 1 0))))))
      (.all (.all (.imp (kpmF (f+2) 1 0) (.all (fiff (.mem 0 1)
        (fex (fex (fand (.mem 1 4) (fand (kpmF (f+5) 1 0) (.all (.imp (.mem 0 3) (.mem 0 1)))))))))))))))
def vstF (a v : Nat) : SetForm :=
  fand (isOrdAt a) (fex (fand (vaF (a+1) 0) (.all (fiff (.mem 0 (v+2))
    (fex (fex (fand (.mem 1 (a+4)) (fand (kpmF 3 1 0) (.all (.imp (.mem 0 3) (.mem 0 1)))))))))))

section
variable {M : SetModel}
theorem s_vaF (ρ : Nat → M.Carrier) (a f : Nat) :
    SatSet M ρ (vaF a f) ↔ IsVApprox M (ρ a) (ρ f) := by
  simp only [vaF, s_ex, s_and, s_all, s_imp, s_iff, s_mem, s_eq, s_kpF, s_kpmF, s_isOrdAt, e0, eS, IsVApprox]
theorem s_vstF (ρ : Nat → M.Carrier) (a v : Nat) :
    SatSet M ρ (vstF a v) ↔ IsVStage M (ρ a) (ρ v) := by
  simp only [vstF, s_ex, s_and, s_all, s_imp, s_iff, s_mem, s_eq, s_kpmF, s_vaF, s_isOrdAt, e0, eS, IsVStage]
end

def badF : SetForm :=
  fand (.mem 0 1) (fex (fex (fand (kpmF 4 2 1) (fand (kpmF 5 2 0) (fneg (.eq 1 0))))))

theorem approx_agree {M : SetModel} (hM : ZFBaseModel M) {α f f' : M.Carrier}
    (hf : IsVApprox M α f) (hf' : IsVApprox M α f') :
    ∀ β, M.mem β α → ∀ w w', IsKPairMem M f β w → IsKPairMem M f' β w' → w = w' := by
  let ρ : Nat → M.Carrier := fun i => if i = 0 then α else if i = 1 then f else f'
  have hbad : ∀ β, SatSet M (extEnv ρ β) badF ↔
      (M.mem β α ∧ ∃ w w', IsKPairMem M f β w ∧ IsKPairMem M f' β w' ∧ ¬ w = w') := by
    intro β
    simp only [badF, s_and, s_ex, s_neg, s_mem, s_eq, s_kpmF, e0, eS]
    exact Iff.rfl
  intro β hβ w w' hw hw'
  apply Classical.byContradiction
  intro hne
  obtain ⟨m, hm1, hm2⟩ := hM.found badF ρ ⟨β, (hbad β).2 ⟨hβ, w, w', hw, hw', hne⟩⟩
  obtain ⟨hmα, u, u', hu, hu', hne'⟩ := (hbad m).1 hm1
  have good : ∀ γ, M.mem γ m → ∀ x x', IsKPairMem M f γ x → IsKPairMem M f' γ x' → x = x' := by
    intro γ hγ x x' hx hx'
    apply Classical.byContradiction
    intro hxx
    exact hm2 γ hγ ((hbad γ).2 ⟨hf.1.1 m γ hγ hmα, x, x', hx, hx', hxx⟩)
  apply hne'
  apply hM.ext
  intro z
  rw [hf.2.2.2.2 m u hu z, hf'.2.2.2.2 m u' hu' z]
  constructor
  · rintro ⟨γ, x, hγ, hx, hz⟩
    obtain ⟨x', hx'⟩ := hf'.2.2.1 γ (hf.1.1 m γ hγ hmα)
    exact ⟨γ, x', hγ, hx', by rw [← good γ hγ x x' hx hx']; exact hz⟩
  · rintro ⟨γ, x', hγ, hx', hz⟩
    obtain ⟨x, hx⟩ := hf.2.2.1 γ (hf.1.1 m γ hγ hmα)
    exact ⟨γ, x, hγ, hx, by rw [good γ hγ x x' hx hx']; exact hz⟩

theorem vstage_unique {M : SetModel} (hM : ZFBaseModel M) {α v v' : M.Carrier}
    (h : IsVStage M α v) (h' : IsVStage M α v') : v = v' := by
  obtain ⟨_, f, hf, hv⟩ := h
  obtain ⟨_, f', hf', hv'⟩ := h'
  have ag := approx_agree hM hf hf'
  apply hM.ext
  intro z
  rw [hv z, hv' z]
  constructor
  · rintro ⟨γ, x, hγ, hx, hz⟩
    obtain ⟨x', hx'⟩ := hf'.2.2.1 γ hγ
    exact ⟨γ, x', hγ, hx', by rw [← ag γ hγ x x' hx hx']; exact hz⟩
  · rintro ⟨γ, x', hγ, hx', hz⟩
    obtain ⟨x, hx⟩ := hf.2.2.1 γ hγ
    exact ⟨γ, x, hγ, hx, by rw [ag γ hγ x x' hx hx']; exact hz⟩

theorem topext_of {M N : SetModel} {emb : M.Carrier → N.Carrier} (hM : ZFBaseModel M)
    (he : IsElemEmb M N emb) (hend : IsEndExt M N emb) : IsTopExt M N emb := by
  refine ⟨hend, fun y hy α _ v hv hyv => hy ?_⟩
  have hN := zf_transfer hM he
  have h1 : SatSet N (fun i => emb ((fun _ => α) i)) (fex (vstF 1 0)) := by
    rw [s_ex]; exact ⟨v, (s_vstF _ 1 0).2 hv⟩
  obtain ⟨v0, hv0⟩ := (s_ex _ _).1 ((he _ _).2 h1)
  have h2 := (he _ _).1 hv0
  have henv : (fun i => emb (extEnv (fun _ => α) v0 i)) = extEnv (fun _ => emb α) (emb v0) := by
    funext i; cases i <;> rfl
  rw [henv, s_vstF] at h2
  have := vstage_unique hN hv h2
  subst this
  exact hend v0 y hyv

theorem part2 (M N : SetModel) (emb : M.Carrier → N.Carrier) (hM : ZFBaseModel M)
    (he : IsElemEmb M N emb) (hend : IsEndExt M N emb) :
    ZFBaseModel N ∧ IsTopExt M N emb ∧
      (∀ φ : SetForm, IsClosedAt 0 φ → (FOHolds M φ ↔ FOHolds N φ)) := by
  obtain ⟨m0, _⟩ := hM.empty
  exact ⟨zf_transfer hM he, topext_of hM he hend, fun φ hc => foholds_iff he m0 φ hc⟩

end OMA.S_mo_189000.P

namespace OMA.S_mo_189000.P
open OMA.S_mo_189000

open Classical in
noncomputable def ofP (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => ofP P n ||| (if P n then 2^n else 0)

theorem tb_ofP (P : Nat → Prop) : ∀ (n i : Nat), (ofP P n).testBit i = true ↔ (i < n ∧ P i)
  | 0, i => by simp [ofP]
  | n+1, i => by
      rw [ofP, Nat.testBit_or, Bool.or_eq_true, tb_ofP P n i]
      by_cases hP : P n
      · rw [if_pos hP, Nat.testBit_two_pow]
        constructor
        · rintro (⟨h1, h2⟩ | h)
          · exact ⟨by omega, h2⟩
          · have : n = i := of_decide_eq_true h
            subst this; exact ⟨by omega, hP⟩
        · rintro ⟨h1, h2⟩
          by_cases hi : i < n
          · exact Or.inl ⟨hi, h2⟩
          · exact Or.inr (decide_eq_true (by omega))
      · rw [if_neg hP, Nat.zero_testBit]
        constructor
        · rintro (⟨h1, h2⟩ | h)
          · exact ⟨by omega, h2⟩
          · exact absurd h Bool.false_ne_true
        · rintro ⟨h1, h2⟩
          by_cases hi : i < n
          · exact Or.inl ⟨hi, h2⟩
          · have : i = n := by omega
            subst this; exact absurd h2 hP

theorem lt_of_tb {a b : Nat} (h : b.testBit a = true) : a < b :=
  Nat.lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 2)) (Nat.ge_two_pow_of_testBit h)

theorem hf_mem (a b : Nat) : hfModel.mem a b ↔ b.testBit a = true := Iff.rfl

noncomputable def bnd (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => bnd g n + g n + 1

theorem lt_bnd (g : Nat → Nat) : ∀ n x, x < n → g x < bnd g n
  | 0, x, h => absurd h (Nat.not_lt_zero x)
  | n+1, x, h => by
      rw [bnd]
      by_cases hx : x < n
      · have := lt_bnd g n x hx; omega
      · have : x = n := by omega
        subst this; omega

theorem hf_found (P : Nat → Prop) : ∀ n x, x < n → P x →
    ∃ m, P m ∧ ∀ z, m.testBit z = true → ¬ P z
  | 0, x, h, _ => absurd h (Nat.not_lt_zero x)
  | n+1, x, h, hx => by
      by_cases hc : ∃ z, x.testBit z = true ∧ P z
      · obtain ⟨z, hz, hPz⟩ := hc
        exact hf_found P n z (by have := lt_of_tb hz; omega) hPz
      · exact ⟨x, hx, fun z hz hPz => hc ⟨z, hz, hPz⟩⟩

theorem part4 : ZFBaseModel hfModel ∧ IsCountable hfModel := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨fun n => n, fun x => ⟨x, rfl⟩⟩⟩
  · intro (x : Nat) (y : Nat) h
    exact Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.2 (h i)
  · refine ⟨(0 : Nat), fun (z : Nat) h => ?_⟩
    have : Nat.testBit 0 z = true := h
    rw [Nat.zero_testBit] at this; exact Bool.false_ne_true this
  · intro (x : Nat) (y : Nat)
    refine ⟨ofP (fun z => z = x ∨ z = y) (x + y + 1), fun (z : Nat) => ?_⟩
    show (ofP _ _).testBit z = true ↔ _
    rw [tb_ofP]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩
      rcases h with h | h <;> (subst h; omega)
  · intro (x : Nat)
    refine ⟨ofP (fun z => ∃ y : Nat, x.testBit y = true ∧ y.testBit z = true) x, fun (z : Nat) => ?_⟩
    show (ofP _ _).testBit z = true ↔ ∃ y : Nat, x.testBit y = true ∧ y.testBit z = true
    rw [tb_ofP]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩
      obtain ⟨y, h1, h2⟩ := h
      have := lt_of_tb h1; have := lt_of_tb h2
      omega
  · intro (x : Nat)
    refine ⟨ofP (fun z => ∀ w : Nat, z.testBit w = true → x.testBit w = true) (x + 1), fun (z : Nat) => ?_⟩
    show (ofP _ _).testBit z = true ↔ ∀ w : Nat, z.testBit w = true → x.testBit w = true
    rw [tb_ofP]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩
      have : z = z &&& x := Nat.eq_of_testBit_eq fun i => by
        rw [Nat.testBit_and]
        cases hz : Nat.testBit z i
        · rfl
        · rw [h i hz]; rfl
      have : z ≤ x := by rw [this]; exact Nat.and_le_right
      omega
  · intro φ ρ (a : Nat)
    refine ⟨ofP (fun z => a.testBit z = true ∧ SatSet hfModel (extEnv ρ z) φ) a, fun (z : Nat) => ?_⟩
    show (ofP _ _).testBit z = true ↔ a.testBit z = true ∧ SatSet hfModel (extEnv ρ z) φ
    rw [tb_ofP]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨lt_of_tb h.1, h⟩
  · intro φ ρ (a : Nat) h
    have hc : ∀ x : Nat, ∃ y : Nat, a.testBit x = true → SatSet hfModel (extEnv (extEnv ρ x) y) φ := by
      intro x
      by_cases hx : a.testBit x = true
      · obtain ⟨y, hy⟩ := h x hx; exact ⟨y, fun _ => hy⟩
      · exact ⟨0, fun h' => absurd h' hx⟩
    let g : Nat → Nat := fun x => Classical.choose (hc x)
    refine ⟨ofP (fun y => ∃ x, x < a ∧ a.testBit x = true ∧ y = g x) (bnd g a), fun (x : Nat) hx => ?_⟩
    refine ⟨g x, ?_, Classical.choose_spec (hc x) hx⟩
    show (ofP _ _).testBit (g x) = true
    rw [tb_ofP]
    exact ⟨lt_bnd g a x (lt_of_tb hx), x, lt_of_tb hx, hx, rfl⟩
  · intro φ ρ ⟨(x : Nat), hx⟩
    exact hf_found (fun m => SatSet hfModel (extEnv ρ m) φ) (x + 1) x (Nat.lt_succ_self _) hx

end OMA.S_mo_189000.P

namespace OMA.S_mo_189000.P
open OMA.S_mo_189000

/-! enumerations -/
def nxt : Nat × Nat → Nat × Nat
  | (0, b) => (b + 1, 0)
  | (a + 1, b) => (a, b + 1)

def sq : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => nxt (sq n)

theorem sq_shift : ∀ (k n a b : Nat), sq n = (a + k, b) → sq (n + k) = (a, b + k)
  | 0, n, a, b, h => h
  | k + 1, n, a, b, h => by
      have h1 := sq_shift k n (a + 1) b (by rw [h]; congr 1; omega)
      show nxt (sq (n + k)) = _
      rw [h1]; show (a, b + k + 1) = _; rfl

theorem sq_diag : ∀ s, ∃ n, sq n = (s, 0)
  | 0 => ⟨0, rfl⟩
  | s + 1 => by
      obtain ⟨n, hn⟩ := sq_diag s
      have := sq_shift s n 0 0 (by rw [hn, Nat.zero_add])
      refine ⟨n + s + 1, ?_⟩
      show nxt (sq (n + s)) = _
      rw [this]; rw [Nat.zero_add]; rfl

theorem sq_surj (a b : Nat) : ∃ n, sq n = (a, b) := by
  obtain ⟨n, hn⟩ := sq_diag (a + b)
  have := sq_shift b n a 0 hn
  rw [Nat.zero_add] at this
  exact ⟨n + b, this⟩

def decF : Nat → Nat → SetForm
  | 0, _ => .bot
  | f + 1, n =>
    if n % 5 = 0 then .mem (sq (n / 5)).1 (sq (n / 5)).2
    else if n % 5 = 1 then .eq (sq (n / 5)).1 (sq (n / 5)).2
    else if n % 5 = 2 then .bot
    else if n % 5 = 3 then .imp (decF f (sq (n / 5)).1) (decF f (sq (n / 5)).2)
    else .all (decF f (n / 5))

theorem decF_surj : ∀ φ : SetForm, ∃ n e, ∀ f, e ≤ f → decF f n = φ
  | .mem i j => by
      obtain ⟨m, hm⟩ := sq_surj i j
      refine ⟨5 * m, 1, fun f hf => ?_⟩
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have h1 : 5 * m % 5 = 0 := by omega
      have h2 : 5 * m / 5 = m := by omega
      simp only [decF, h1, h2, hm, if_true]
  | .eq i j => by
      obtain ⟨m, hm⟩ := sq_surj i j
      refine ⟨5 * m + 1, 1, fun f hf => ?_⟩
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have h1 : (5 * m + 1) % 5 = 1 := by omega
      have h2 : (5 * m + 1) / 5 = m := by omega
      simp only [decF, h1, h2, hm]; rfl
  | .bot => ⟨2, 1, fun f hf => by
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      simp [decF]⟩
  | .imp φ ψ => by
      obtain ⟨n1, e1, h1⟩ := decF_surj φ
      obtain ⟨n2, e2, h2⟩ := decF_surj ψ
      obtain ⟨m, hm⟩ := sq_surj n1 n2
      refine ⟨5 * m + 3, e1 + e2 + 1, fun f hf => ?_⟩
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have k1 : (5 * m + 3) % 5 = 3 := by omega
      have k2 : (5 * m + 3) / 5 = m := by omega
      simp only [decF, k1, k2, hm]
      rw [h1 f' (by omega), h2 f' (by omega)]; rfl
  | .all φ => by
      obtain ⟨n1, e1, h1⟩ := decF_surj φ
      refine ⟨5 * n1 + 4, e1 + 1, fun f hf => ?_⟩
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have k1 : (5 * n1 + 4) % 5 = 4 := by omega
      have k2 : (5 * n1 + 4) / 5 = n1 := by omega
      simp only [decF, k1, k2]
      rw [h1 f' (by omega)]; rfl

def dec (m : Nat) : SetForm := decF (sq m).1 (sq m).2

theorem dec_surj (φ : SetForm) : ∃ m, dec m = φ := by
  obtain ⟨n, e, h⟩ := decF_surj φ
  obtain ⟨m, hm⟩ := sq_surj e n
  exact ⟨m, by simp only [dec, hm]; exact h e (Nat.le_refl e)⟩

/-! existential closure -/
def exN (k : Nat) (φ : SetForm) : SetForm := fneg (allN k (fneg φ))

theorem prep_ext {α : Type} (k : Nat) (τ σ : Nat → α) (a : α) :
    extEnv (prep k τ σ) a = prep (k + 1) (extEnv τ a) σ := by
  funext i
  cases i with
  | zero => simp [prep, e0, eS]
  | succ i =>
    by_cases hi : i < k
    · simp [prep, hi, e0, eS]
    · have : ¬ (i + 1 < k + 1) := by omega
      simp [prep, hi, this, e0, eS]

theorem sat_allN_iff (M : SetModel) : ∀ (k : Nat) (φ : SetForm) (σ : Nat → M.Carrier),
    SatSet M σ (allN k φ) ↔ ∀ τ, SatSet M (prep k τ σ) φ
  | 0, φ, σ => by
      have : ∀ τ, prep 0 τ σ = σ := fun τ => by funext i; simp [prep, e0, eS]
      simp only [allN, this]; exact ⟨fun h _ => h, fun h => h (fun _ => σ 0)⟩
  | k + 1, φ, σ => by
      rw [allN, sat_allN_iff M k (.all φ) σ]
      simp only [s_all, prep_ext]
      constructor
      · intro h τ
        have := h (fun i => τ (i + 1)) (τ 0)
        have e : extEnv (fun i => τ (i + 1)) (τ 0) = τ := by funext i; cases i <;> rfl
        rw [e] at this; exact this
      · intro h τ a; exact h _

theorem s_exN {M : SetModel} (k : Nat) (φ : SetForm) (σ : Nat → M.Carrier) :
    SatSet M σ (exN k φ) ↔ ∃ τ, SatSet M (prep k τ σ) φ := by
  rw [exN, s_neg, sat_allN_iff]
  simp only [s_neg]
  exact ⟨fun h => Classical.byContradiction fun h1 => h fun τ hτ => h1 ⟨τ, hτ⟩,
    fun ⟨τ, hτ⟩ h => h τ hτ⟩

/-! ZF helper lemmas -/
section ZF
variable {M : SetModel} (hM : ZFBaseModel M)
include hM

theorem bunion (x y : M.Carrier) : ∃ d, ∀ z, M.mem z d ↔ M.mem z x ∨ M.mem z y := by
  obtain ⟨p, hp⟩ := hM.pair x y
  obtain ⟨d, hd⟩ := hM.union p
  refine ⟨d, fun z => ?_⟩
  rw [hd z]
  constructor
  · rintro ⟨w, hw, hz⟩
    rcases (hp w).1 hw with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (h | h)
    · exact ⟨x, (hp x).2 (Or.inl rfl), h⟩
    · exact ⟨y, (hp y).2 (Or.inr rfl), h⟩

theorem ord_bound (B : M.Carrier) : ∃ δ, IsOrd M δ ∧ ∀ y, M.mem y B → IsOrd M y → M.mem y δ := by
  obtain ⟨s, hs⟩ := hM.sep isOrdF (fun _ => B) B
  have hs' : ∀ z, M.mem z s ↔ M.mem z B ∧ IsOrd M z := fun z => by
    rw [hs z, s_isOrd]; exact Iff.rfl
  obtain ⟨u, hu⟩ := hM.union s
  obtain ⟨d, hd⟩ := bunion hM s u
  have hdo : ∀ y, M.mem y d → IsOrd M y := by
    intro y hy
    rcases (hd y).1 hy with h | h
    · exact ((hs' y).1 h).2
    · obtain ⟨w, hw, hyw⟩ := (hu y).1 h
      exact ord_mem ((hs' w).1 hw).2 hyw
  refine ⟨d, ⟨fun y z hz hy => ?_, fun β hb => (hdo β hb).1⟩, fun y hy hyo => (hd y).2 (Or.inl ((hs' y).2 ⟨hy, hyo⟩))⟩
  rcases (hd y).1 hy with h | h
  · exact (hd z).2 (Or.inr ((hu z).2 ⟨y, h, hz⟩))
  · obtain ⟨w, hw, hyw⟩ := (hu y).1 h
    exact (hd z).2 (Or.inr ((hu z).2 ⟨w, hw, ((hs' w).1 hw).2.1 y z hz hyw⟩))

theorem ord_two (a b : M.Carrier) (ha : IsOrd M a) (hb : IsOrd M b) :
    ∃ δ, IsOrd M δ ∧ M.mem a δ ∧ M.mem b δ := by
  obtain ⟨p, hp⟩ := hM.pair a b
  obtain ⟨δ, hδ, h⟩ := ord_bound hM p
  exact ⟨δ, hδ, h a ((hp a).2 (Or.inl rfl)) ha, h b ((hp b).2 (Or.inr rfl)) hb⟩

theorem ord_ex : ∃ α, IsOrd M α := by
  obtain ⟨e, he⟩ := hM.empty
  exact ⟨e, fun y _ _ hy => absurd hy (he y), fun β hb => absurd hb (he β)⟩
end ZF

end OMA.S_mo_189000.P

namespace OMA.S_mo_189000.P
open OMA.S_mo_189000

theorem sat_env_eq {M : SetModel} {ρ σ : Nat → M.Carrier} (φ : SetForm) (h : ∀ j, ρ j = σ j) :
    SatSet M ρ φ ↔ SatSet M σ φ := by
  have : ρ = σ := funext h
  rw [this]

section KM
variable {M : SetModel} (enum : Nat → M.Carrier)

def mix (τ : Nat → M.Carrier) : Nat → M.Carrier :=
  fun i => if i % 2 = 0 then enum (i / 2) else τ (i / 2)

theorem mix_even (τ : Nat → M.Carrier) (q : Nat) : mix enum τ (2 * q) = enum q := by
  simp only [mix]; rw [if_pos (by omega)]; congr 1; omega
theorem mix_odd (τ : Nat → M.Carrier) (k : Nat) : mix enum τ (2 * k + 1) = τ k := by
  simp only [mix]; rw [if_neg (by omega)]; congr 1; omega
theorem mix_one (τ : Nat → M.Carrier) : mix enum τ 1 = τ 0 := mix_odd enum τ 0

def good (Γ : SetForm) : Prop :=
  ∀ α, IsOrd M α → ∃ τ, SatSet M (mix enum τ) Γ ∧ M.mem α (τ 0)
def ordC (Γ : SetForm) : Prop :=
  ∀ τ, SatSet M (mix enum τ) Γ → IsOrd M (τ 0)

theorem not_good {Γ : SetForm} (h : ¬ good enum Γ) :
    ∃ α, IsOrd M α ∧ ∀ τ, SatSet M (mix enum τ) Γ → ¬ M.mem α (τ 0) :=
  Classical.byContradiction fun h1 => h fun α hα => Classical.byContradiction fun h2 =>
    h1 ⟨α, hα, fun τ hτ hm => h2 ⟨τ, hτ, hm⟩⟩

theorem good_split (hM : ZFBaseModel M) (Γ φ : SetForm) (hg : good enum Γ) (ho : ordC enum Γ) :
    good enum (fand Γ φ) ∨ good enum (fand Γ (fneg φ)) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨α1, h1, k1⟩ := not_good enum (fun h => hn (Or.inl h))
  obtain ⟨α2, h2, k2⟩ := not_good enum (fun h => hn (Or.inr h))
  obtain ⟨δ, hδ, d1, d2⟩ := ord_two hM α1 α2 h1 h2
  obtain ⟨τ, hτ, hm⟩ := hg δ hδ
  have ht := (ho τ hτ).1
  by_cases hφ : SatSet M (mix enum τ) φ
  · exact k1 τ ((s_and _ _ _).2 ⟨hτ, hφ⟩) (ht δ α1 d1 hm)
  · exact k2 τ ((s_and _ _ _).2 ⟨hτ, hφ⟩) (ht δ α2 d2 hm)

theorem good_triv (Γ : SetForm) (hg : good enum Γ) : good enum (fand Γ (.imp .bot .bot)) := by
  intro α hα
  obtain ⟨τ, hτ, hm⟩ := hg α hα
  exact ⟨τ, (s_and _ _ _).2 ⟨hτ, id⟩, hm⟩

theorem good_wit (Γ ψ : SetForm) (K : Nat) (hc : IsClosedAt K (fand Γ (fneg (.all ψ))))
    (hg : good enum (fand Γ (fneg (.all ψ)))) :
    good enum (fand (fand Γ (fneg (.all ψ))) (fneg (ren (extEnv (fun j => j) (2 * K + 3)) ψ))) := by
  intro α hα
  obtain ⟨τ, hτ, hm⟩ := hg α hα
  have hna : ¬ ∀ a, SatSet M (extEnv (mix enum τ) a) ψ := ((s_and _ _ _).1 hτ).2
  obtain ⟨a, ha⟩ : ∃ a, ¬ SatSet M (extEnv (mix enum τ) a) ψ :=
    Classical.byContradiction fun h => hna fun a => Classical.byContradiction fun h' => h ⟨a, h'⟩
  let τ' : Nat → M.Carrier := fun k => if k = K + 1 then a else τ k
  have hag : ∀ i, i < K → mix enum τ i = mix enum τ' i := by
    intro i hi
    simp only [mix, τ']
    by_cases he : i % 2 = 0
    · rw [if_pos he, if_pos he]
    · rw [if_neg he, if_neg he, if_neg (by omega)]
  have hcK : IsClosedAt (K + 1) ψ := hc.1.2.1.1
  refine ⟨τ', (s_and _ _ _).2 ⟨(sat_agree M _ K _ _ hc hag).1 hτ, ?_⟩, ?_⟩
  · rw [s_neg, sat_ren]
    intro hx
    apply ha
    have e : (fun i => mix enum τ' (extEnv (fun j => j) (2 * K + 3) i)) = extEnv (mix enum τ') a := by
      funext i
      cases i with
      | zero =>
        show mix enum τ' (2 * (K + 1) + 1) = a
        rw [mix_odd]; simp [τ']
      | succ i => rfl
    rw [e] at hx
    refine (sat_agree M ψ (K + 1) _ _ hcK (fun i hi => ?_)).1 hx
    cases i with
    | zero => rfl
    | succ i => exact (hag i (by omega)).symm
  · show M.mem α (if 0 = K + 1 then a else τ 0)
    rw [if_neg (by omega)]; exact hm

theorem good_ord (hM : ZFBaseModel M) (Γ : SetForm) (hg : good enum Γ) (ho : ordC enum Γ)
    (p : Nat) (hp : IsOrd M (enum p)) : good enum (fand Γ (.mem (2 * p) 1)) := by
  intro β hβ
  obtain ⟨δ, hδ, h1, h2⟩ := ord_two hM _ _ hp hβ
  obtain ⟨τ, hτ, hm⟩ := hg δ hδ
  have ht := (ho τ hτ).1
  refine ⟨τ, (s_and _ _ _).2 ⟨hτ, ?_⟩, ht δ β h2 hm⟩
  show M.mem (mix enum τ (2 * p)) (mix enum τ 1)
  rw [mix_even, mix_one]; exact ht δ _ h1 hm

def rmap (K j : Nat) : Nat := if j % 2 = 0 then K + 2 + j / 2 else j
def chiF (Γ : SetForm) (K i : Nat) : SetForm :=
  fand (isOrdAt 0) (fneg (exN K (fand (ren (rmap K) Γ) (fand (.eq (rmap K i) (K + 1)) (.mem K 1)))))

theorem prep_hi {α : Type} (K n : Nat) (τ σ : Nat → α) : prep K τ σ (K + n) = σ n := by
  simp only [prep]; rw [if_neg (by omega)]; congr 1; omega
theorem prep_lo {α : Type} (K n : Nat) (τ σ : Nat → α) (h : n < K) : prep K τ σ n = τ n := by
  simp only [prep]; rw [if_pos h]

theorem rmap_env (K : Nat) (τ' : Nat → M.Carrier) (x y : M.Carrier) (j : Nat) (hj : j < K) :
    prep K τ' (extEnv (extEnv enum x) y) (rmap K j) = mix enum (fun k => τ' (2 * k + 1)) j := by
  by_cases he : j % 2 = 0
  · have hr : rmap K j = K + (j / 2 + 1 + 1) := by simp only [rmap]; rw [if_pos he]; omega
    rw [hr, prep_hi]; simp only [mix]; rw [if_pos he]; rfl
  · have hr : rmap K j = j := by simp only [rmap]; rw [if_neg he]
    rw [hr, prep_lo K j _ _ hj]; simp only [mix]; rw [if_neg he]; congr 1; omega

theorem s_chiF (Γ : SetForm) (K i : Nat) (hc : IsClosedAt K Γ) (h1 : 1 < K) (hi : i < K)
    (x y : M.Carrier) :
    SatSet M (extEnv (extEnv enum x) y) (chiF Γ K i) ↔
      (IsOrd M y ∧ ¬ ∃ τ, SatSet M (mix enum τ) Γ ∧ mix enum τ i = x ∧ M.mem y (τ 0)) := by
  rw [chiF, s_and, s_isOrdAt, s_neg, s_exN]
  refine and_congr Iff.rfl (not_congr ?_)
  constructor
  · rintro ⟨τ', h⟩
    rw [s_and, s_and, sat_ren, s_eq, s_mem] at h
    obtain ⟨hΓ, heq, hmem⟩ := h
    refine ⟨fun k => τ' (2 * k + 1), ?_, ?_, ?_⟩
    · exact (sat_agree M Γ K _ _ hc (fun j hj => rmap_env enum K τ' x y j hj)).1 hΓ
    · rw [← rmap_env enum K τ' x y i hi, heq, prep_hi K 1]; rfl
    · have e1 := prep_hi K 0 τ' (extEnv (extEnv enum x) y)
      rw [Nat.add_zero] at e1
      rw [e1, prep_lo K 1 _ _ h1] at hmem
      exact hmem
  · rintro ⟨τ, hΓ, heq, hmem⟩
    refine ⟨mix enum τ, ?_⟩
    have hτ : (fun k => mix enum τ (2 * k + 1)) = τ := funext fun k => mix_odd enum τ k
    rw [s_and, s_and, sat_ren, s_eq, s_mem]
    refine ⟨?_, ?_, ?_⟩
    · refine (sat_agree M Γ K _ _ hc (fun j hj => ?_)).2 hΓ
      rw [rmap_env enum K _ x y j hj, hτ]
    · rw [rmap_env enum K _ x y i hi, hτ, prep_hi K 1]; exact heq
    · have e1 := prep_hi K 0 (mix enum τ) (extEnv (extEnv enum x) y)
      rw [Nat.add_zero] at e1
      rw [e1, prep_lo K 1 _ _ h1, mix_one]
      exact hmem

theorem good_omit (hM : ZFBaseModel M) (hen : ∀ x, ∃ n, enum n = x) (Γ : SetForm)
    (ho : ordC enum Γ) (i p : Nat) (hg : good enum (fand Γ (.mem i (2 * p)))) :
    ∃ q, good enum (fand (fand Γ (.mem i (2 * p))) (.eq i (2 * q))) := by
  obtain ⟨K0, hK0⟩ := closed_ex Γ
  have hc : IsClosedAt (K0 + i + 2) Γ := closed_mono Γ K0 _ hK0 (by omega)
  apply Classical.byContradiction
  intro hne
  have hyp : ∀ x, M.mem x (enum p) →
      ∃ y, SatSet M (extEnv (extEnv enum x) y) (chiF Γ (K0 + i + 2) i) := by
    intro x hx
    obtain ⟨q, rfl⟩ := hen x
    obtain ⟨α, hα, hτ⟩ := not_good enum (fun h => hne ⟨q, h⟩)
    refine ⟨α, (s_chiF enum Γ _ i hc (by omega) (by omega) _ _).2 ⟨hα, ?_⟩⟩
    rintro ⟨τ, h1, h2, h3⟩
    apply hτ τ _ h3
    rw [s_and, s_and, s_mem, s_eq, mix_even, mix_even, h2]
    exact ⟨⟨h1, hx⟩, rfl⟩
  obtain ⟨B, hB⟩ := hM.coll (chiF Γ (K0 + i + 2) i) enum (enum p) hyp
  obtain ⟨δ, hδ, hδB⟩ := ord_bound hM B
  obtain ⟨τ, hτ, hm⟩ := hg δ hδ
  rw [s_and, s_mem, mix_even] at hτ
  obtain ⟨y, hyB, hy⟩ := hB _ hτ.2
  rw [s_chiF enum Γ _ i hc (by omega) (by omega)] at hy
  exact hy.2 ⟨τ, hτ.1, rfl, (ho τ hτ.1).1 δ y (hδB y hyB hy.1) hm⟩

end KM
end OMA.S_mo_189000.P

namespace OMA.S_mo_189000.P
open OMA.S_mo_189000

section KM2
variable {M : SetModel} (enum : Nat → M.Carrier)

noncomputable def cb (φ : SetForm) : Nat := Classical.choose (closed_ex φ)
theorem cb_spec (φ : SetForm) : IsClosedAt (cb φ) φ := Classical.choose_spec (closed_ex φ)

def wit : SetForm → Nat → SetForm
  | .all ψ, d => fneg (ren (extEnv (fun j => j) d) ψ)
  | _, _ => .imp .bot .bot

def omF (n : Nat) : SetForm := .mem (sq (n / 2)).1 (2 * (sq (n / 2)).2)

open Classical in
noncomputable def step (n : Nat) (Γ : SetForm) : SetForm :=
  if n % 2 = 0 then
    (if good enum (fand Γ (dec (n / 2))) then fand Γ (dec (n / 2))
     else fand (fand Γ (fneg (dec (n / 2)))) (wit (dec (n / 2)) (2 * cb (fand Γ (fneg (dec (n / 2)))) + 3)))
  else
    (if h : ∃ q, good enum (fand (fand Γ (omF n)) (.eq (sq (n / 2)).1 (2 * q)))
     then fand (fand Γ (omF n)) (.eq (sq (n / 2)).1 (2 * Classical.choose h))
     else fand Γ (fneg (omF n)))

theorem step_sub (n : Nat) (Γ : SetForm) (τ : Nat → M.Carrier)
    (h : SatSet M (mix enum τ) (step enum n Γ)) : SatSet M (mix enum τ) Γ := by
  unfold step at h
  split at h
  · split at h
    · exact ((s_and _ _ _).1 h).1
    · exact ((s_and _ _ _).1 ((s_and _ _ _).1 h).1).1
  · split at h
    · exact ((s_and _ _ _).1 ((s_and _ _ _).1 h).1).1
    · exact ((s_and _ _ _).1 h).1

theorem step_good (hM : ZFBaseModel M) (hen : ∀ x, ∃ n, enum n = x) (n : Nat) (Γ : SetForm)
    (hg : good enum Γ) (ho : ordC enum Γ) : good enum (step enum n Γ) := by
  unfold step
  split
  · split
    · assumption
    · rename_i h
      rcases good_split enum hM Γ (dec (n / 2)) hg ho with h' | h'
      · exact absurd h' h
      · revert h'
        generalize dec (n / 2) = φ
        intro h'
        cases φ with
        | all ψ => exact good_wit enum Γ ψ _ (cb_spec _) h'
        | mem i j => exact good_triv enum _ h'
        | eq i j => exact good_triv enum _ h'
        | bot => exact good_triv enum _ h'
        | imp a b => exact good_triv enum _ h'
  · split
    · rename_i h; exact Classical.choose_spec h
    · rename_i h
      rcases good_split enum hM Γ (omF n) hg ho with h' | h'
      · exact absurd (good_omit enum hM hen Γ ho _ _ h') h
      · exact h'

noncomputable def G : Nat → SetForm
  | 0 => isOrdAt 1
  | n + 1 => step enum n (G n)

theorem G_sub (n : Nat) : ∀ m, n ≤ m → ∀ τ, SatSet M (mix enum τ) (G enum m) → SatSet M (mix enum τ) (G enum n)
  | 0, h, τ, hτ => by
      have : n = 0 := by omega
      subst this; exact hτ
  | m + 1, h, τ, hτ => by
      by_cases hn : n = m + 1
      · subst hn; exact hτ
      · exact G_sub n m (by omega) τ (step_sub enum m _ τ hτ)

theorem G_ord (n : Nat) : ordC enum (G enum n) := fun τ h => by
  have := G_sub enum 0 n (Nat.zero_le n) τ h
  have h2 := (s_isOrdAt (mix enum τ) 1).1 this
  rw [mix_one] at h2; exact h2

theorem G_good (hM : ZFBaseModel M) (hen : ∀ x, ∃ n, enum n = x) : ∀ n, good enum (G enum n)
  | 0 => by
      intro α hα
      obtain ⟨δ, hδ, h1, _⟩ := ord_two hM α α hα hα
      refine ⟨fun _ => δ, ?_, h1⟩
      show SatSet M _ (isOrdAt 1)
      rw [s_isOrdAt, mix_one]; exact hδ
  | n + 1 => step_good enum hM hen n _ (G_good hM hen n) (G_ord enum n)

/-! the theory -/
def Th (φ : SetForm) : Prop :=
  ∃ n, ∀ τ, SatSet M (mix enum τ) (G enum n) → SatSet M (mix enum τ) φ

theorem Th_of {φ : SetForm} (h : ∀ τ, SatSet M (mix enum τ) φ) : Th enum φ := ⟨0, fun τ _ => h τ⟩
theorem Th_mp {φ ψ : SetForm} (h : Th enum φ)
    (hi : ∀ τ, SatSet M (mix enum τ) φ → SatSet M (mix enum τ) ψ) : Th enum ψ := by
  obtain ⟨n, hn⟩ := h; exact ⟨n, fun τ hτ => hi τ (hn τ hτ)⟩
theorem Th_mp2 {φ ψ χ : SetForm} (h1 : Th enum φ) (h2 : Th enum ψ)
    (hi : ∀ τ, SatSet M (mix enum τ) φ → SatSet M (mix enum τ) ψ → SatSet M (mix enum τ) χ) :
    Th enum χ := by
  obtain ⟨n1, k1⟩ := h1
  obtain ⟨n2, k2⟩ := h2
  exact ⟨n1 + n2, fun τ hτ => hi τ (k1 τ (G_sub enum n1 _ (by omega) τ hτ))
    (k2 τ (G_sub enum n2 _ (by omega) τ hτ))⟩

section
variable (hM : ZFBaseModel M) (hen : ∀ x, ∃ n, enum n = x)
include hM hen

theorem Th_bot : ¬ Th enum .bot := by
  rintro ⟨n, hn⟩
  obtain ⟨α, hα⟩ := ord_ex hM
  obtain ⟨τ, hτ, _⟩ := G_good enum hM hen n α hα
  exact hn τ hτ

theorem Th_cons {φ : SetForm} (h : Th enum φ) (h' : Th enum (fneg φ)) : False :=
  Th_bot enum hM hen (Th_mp2 enum h h' (fun _ a b => b a))

theorem step_even (k : Nat) (Γ : SetForm) :
    (good enum (fand Γ (dec k)) ∧ step enum (2 * k) Γ = fand Γ (dec k)) ∨
    (¬ good enum (fand Γ (dec k)) ∧ step enum (2 * k) Γ =
      fand (fand Γ (fneg (dec k))) (wit (dec k) (2 * cb (fand Γ (fneg (dec k))) + 3))) := by
  have e1 : 2 * k % 2 = 0 := by omega
  have e2 : 2 * k / 2 = k := by omega
  unfold step
  rw [if_pos e1, e2]
  by_cases h : good enum (fand Γ (dec k))
  · left; exact ⟨h, if_pos h⟩
  · right; exact ⟨h, if_neg h⟩

theorem Th_compl (φ : SetForm) : Th enum φ ∨ Th enum (fneg φ) := by
  obtain ⟨k, hk⟩ := dec_surj φ
  rcases step_even enum hM hen k (G enum (2 * k)) with ⟨_, he⟩ | ⟨_, he⟩
  · left; refine ⟨2 * k + 1, fun τ hτ => ?_⟩
    have : G enum (2 * k + 1) = step enum (2 * k) (G enum (2 * k)) := rfl
    rw [this, he, s_and, hk] at hτ; exact hτ.2
  · right; refine ⟨2 * k + 1, fun τ hτ => ?_⟩
    have : G enum (2 * k + 1) = step enum (2 * k) (G enum (2 * k)) := rfl
    rw [this, he, s_and, s_and, hk] at hτ; exact hτ.1.2

theorem Th_henkin (ψ : SetForm) (h : Th enum (fneg (.all ψ))) :
    ∃ d, Th enum (fneg (ren (extEnv (fun j => j) d) ψ)) := by
  obtain ⟨k, hk⟩ := dec_surj (.all ψ)
  have e : G enum (2 * k + 1) = step enum (2 * k) (G enum (2 * k)) := rfl
  rcases step_even enum hM hen k (G enum (2 * k)) with ⟨_, he⟩ | ⟨_, he⟩
  · exfalso
    refine Th_cons enum hM hen ⟨2 * k + 1, fun τ hτ => ?_⟩ h
    rw [e, he, s_and, hk] at hτ; exact hτ.2
  · rw [hk] at he
    refine ⟨2 * cb (fand (G enum (2 * k)) (fneg (.all ψ))) + 3, 2 * k + 1, fun τ hτ => ?_⟩
    rw [e, he, s_and] at hτ; exact hτ.2

theorem Th_omit (i p : Nat) (h : Th enum (.mem i (2 * p))) : ∃ q, Th enum (.eq i (2 * q)) := by
  obtain ⟨m, hm⟩ := sq_surj i p
  have e : G enum (2 * m + 1 + 1) = step enum (2 * m + 1) (G enum (2 * m + 1)) := rfl
  have e1 : (2 * m + 1) % 2 = 1 := by omega
  have e2 : (2 * m + 1) / 2 = m := by omega
  have eo : omF (2 * m + 1) = .mem i (2 * p) := by simp only [omF, e2, hm]
  unfold step at e
  rw [if_neg (by omega)] at e
  split at e
  · rename_i hq
    refine ⟨Classical.choose hq, 2 * m + 1 + 1, fun τ hτ => ?_⟩
    rw [e, s_and] at hτ
    have h3 : (sq ((2 * m + 1) / 2)).1 = i := by rw [e2, hm]
    have h4 := hτ.2
    show mix enum τ i = _
    rw [← h3]; exact h4
  · exfalso
    refine Th_cons enum hM hen h ⟨2 * m + 1 + 1, fun τ hτ => ?_⟩
    rw [e, s_and, eo] at hτ; exact hτ.2

theorem Th_ord (p : Nat) (hp : IsOrd M (enum p)) : Th enum (.mem (2 * p) 1) := by
  obtain ⟨k, hk⟩ := dec_surj (.mem (2 * p) 1)
  have e : G enum (2 * k + 1) = step enum (2 * k) (G enum (2 * k)) := rfl
  rcases step_even enum hM hen k (G enum (2 * k)) with ⟨_, he⟩ | ⟨hn, _⟩
  · refine ⟨2 * k + 1, fun τ hτ => ?_⟩
    rw [e, he, s_and, hk] at hτ; exact hτ.2
  · rw [hk] at hn
    exact absurd (good_ord enum hM _ (G_good enum hM hen _) (G_ord enum _) p hp) hn

theorem Th_iff (ψ : SetForm) (P : Prop) (h : ∀ τ, SatSet M (mix enum τ) ψ ↔ P) : Th enum ψ ↔ P := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨α, hα⟩ := ord_ex hM
    obtain ⟨τ, hτ, _⟩ := G_good enum hM hen n α hα
    exact (h τ).1 (hn τ hτ)
  · intro hP
    rcases Th_compl enum hM hen ψ with h1 | h1
    · exact h1
    · exact absurd (Th_of enum (fun τ => (h τ).2 hP)) (fun h2 => Th_cons enum hM hen h2 h1)
end

/-! the term model -/
theorem Rel_equiv : Equivalence (fun i j : Nat => Th enum (.eq i j)) :=
  ⟨fun i => Th_of enum (fun τ => (rfl : mix enum τ i = mix enum τ i)),
   fun h => Th_mp enum h (fun τ (hτ : mix enum τ _ = mix enum τ _) => (hτ.symm : mix enum τ _ = mix enum τ _)),
   fun h1 h2 => Th_mp2 enum h1 h2 (fun τ (a : mix enum τ _ = mix enum τ _) (b : mix enum τ _ = mix enum τ _) =>
     (a.trans b : mix enum τ _ = mix enum τ _))⟩

def setoidN : Setoid Nat := ⟨fun i j => Th enum (.eq i j), Rel_equiv enum⟩

def memN : Quotient (setoidN enum) → Quotient (setoidN enum) → Prop :=
  Quotient.lift₂ (fun i j => Th enum (.mem i j)) (fun a1 b1 a2 b2 h1 h2 => by
    have h1' : Th enum (.eq a1 a2) := h1
    have h2' : Th enum (.eq b1 b2) := h2
    apply propext
    constructor
    · intro h
      exact Th_mp2 enum (Th_mp2 enum h1' h2' (χ := fand (.eq a1 a2) (.eq b1 b2)) (fun τ a b => (s_and _ _ _).2 ⟨a, b⟩)) h
        (fun τ (ab' : SatSet M (mix enum τ) (fand (.eq a1 a2) (.eq b1 b2)))
          (hm : M.mem (mix enum τ a1) (mix enum τ b1)) => by
          show M.mem (mix enum τ a2) (mix enum τ b2)
          have ab := (s_and _ _ _).1 ab'
          have e1 : mix enum τ a1 = mix enum τ a2 := ab.1
          have e2 : mix enum τ b1 = mix enum τ b2 := ab.2
          rw [← e1, ← e2]; exact hm)
    · intro h
      exact Th_mp2 enum (Th_mp2 enum h1' h2' (χ := fand (.eq a1 a2) (.eq b1 b2)) (fun τ a b => (s_and _ _ _).2 ⟨a, b⟩)) h
        (fun τ (ab' : SatSet M (mix enum τ) (fand (.eq a1 a2) (.eq b1 b2)))
          (hm : M.mem (mix enum τ a2) (mix enum τ b2)) => by
          show M.mem (mix enum τ a1) (mix enum τ b1)
          have ab := (s_and _ _ _).1 ab'
          have e1 : mix enum τ a1 = mix enum τ a2 := ab.1
          have e2 : mix enum τ b1 = mix enum τ b2 := ab.2
          rw [e1, e2]; exact hm))

def NM : SetModel := ⟨Quotient (setoidN enum), memN enum⟩

def qk (k : Nat) : (NM enum).Carrier := Quotient.mk (setoidN enum) k

noncomputable def pidx (hen : ∀ x, ∃ n, enum n = x) (x : M.Carrier) : Nat := Classical.choose (hen x)
theorem pidx_spec (hen : ∀ x, ∃ n, enum n = x) (x : M.Carrier) : enum (pidx enum hen x) = x :=
  Classical.choose_spec (hen x)
noncomputable def embN (hen : ∀ x, ∃ n, enum n = x) (x : M.Carrier) : (NM enum).Carrier :=
  qk enum (2 * pidx enum hen x)

section
variable (hM : ZFBaseModel M) (hen : ∀ x, ∃ n, enum n = x)
include hM hen

theorem truth : ∀ (φ : SetForm) (σ : Nat → Nat),
    SatSet (NM enum) (fun k => qk enum (σ k)) φ ↔ Th enum (ren σ φ)
  | .mem i j, σ => ⟨fun h => h, fun h => h⟩
  | .eq i j, σ => ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  | .bot, σ => ⟨False.elim, Th_bot enum hM hen⟩
  | .imp φ ψ, σ => by
      rw [s_imp, truth φ σ, truth ψ σ]
      show _ ↔ Th enum (.imp (ren σ φ) (ren σ ψ))
      constructor
      · intro h
        rcases Th_compl enum hM hen (ren σ φ) with h1 | h1
        · exact Th_mp enum (h h1) (fun τ hψ _ => hψ)
        · exact Th_mp enum h1 (fun τ hn hφ => absurd hφ hn)
      · intro h h1; exact Th_mp2 enum h h1 (fun τ a b => a b)
  | .all φ, σ => by
      rw [s_all]
      have key : ∀ k, SatSet (NM enum) (extEnv (fun j => qk enum (σ j)) (qk enum k)) φ ↔
          Th enum (ren (extEnv σ k) φ) := fun k => by
        have : extEnv (fun j => qk enum (σ j)) (qk enum k) = fun j => qk enum (extEnv σ k j) := by
          funext j; cases j <;> rfl
        rw [this]; exact truth φ (extEnv σ k)
      have semA : ∀ τ, SatSet M (mix enum τ) (ren σ (.all φ)) ↔
          ∀ a, SatSet M (extEnv (fun j => mix enum τ (σ j)) a) φ := by
        intro τ
        show SatSet M (mix enum τ) (.all (ren (liftR σ) φ)) ↔ _
        rw [s_all]
        exact forall_congr' fun a => by rw [sat_ren, extEnv_liftR]
      have semK : ∀ τ k, SatSet M (mix enum τ) (ren (extEnv σ k) φ) ↔
          SatSet M (extEnv (fun j => mix enum τ (σ j)) (mix enum τ k)) φ := by
        intro τ k
        rw [sat_ren]
        exact sat_env_eq φ (fun j => by cases j <;> rfl)
      constructor
      · intro h
        rcases Th_compl enum hM hen (ren σ (.all φ)) with h1 | h1
        · exact h1
        · exfalso
          obtain ⟨d, hd⟩ := Th_henkin enum hM hen (ren (liftR σ) φ) h1
          have h2 := (key d).1 (h (qk enum d))
          apply Th_cons enum hM hen h2
          refine Th_mp enum hd (fun τ hτ => ?_)
          rw [s_neg] at hτ ⊢
          intro hx
          apply hτ
          rw [semK] at hx
          rw [sat_ren, sat_ren]
          exact (sat_env_eq φ (fun j => by cases j <;> rfl)).1 hx
      · intro h a
        refine Quotient.ind (motive := fun a =>
          SatSet (NM enum) (extEnv (fun j => qk enum (σ j)) a) φ) (fun k => ?_) a
        exact (key k).2 (Th_mp enum h (fun τ hτ => (semK τ k).2 ((semA τ).1 hτ (mix enum τ k))))


theorem embN_elem : IsElemEmb M (NM enum) (embN enum hen) := by
  intro φ ρ
  have := truth enum hM hen φ (fun k => 2 * pidx enum hen (ρ k))
  refine Iff.trans ?_ this.symm
  refine (Th_iff enum hM hen _ _ (fun τ => ?_)).symm
  rw [sat_ren]
  exact sat_env_eq φ (fun j => by rw [mix_even, pidx_spec enum hen])

theorem embN_end : IsEndExt M (NM enum) (embN enum hen) := by
  intro x y hy
  revert hy
  refine Quotient.ind (motive := fun y => (NM enum).mem y (embN enum hen x) →
    ∃ z, y = embN enum hen z) (fun k hk => ?_) y
  obtain ⟨q, hq⟩ := Th_omit enum hM hen k (pidx enum hen x) hk
  refine ⟨enum q, ?_⟩
  apply Quotient.sound
  show Th enum (.eq k (2 * pidx enum hen (enum q)))
  exact Th_mp enum hq (fun τ (h : mix enum τ k = mix enum τ (2 * q)) => by
    show mix enum τ k = mix enum τ (2 * pidx enum hen (enum q))
    rw [h, mix_even, mix_even, pidx_spec enum hen])

theorem embN_proper : IsProperOrdExt M (NM enum) (embN enum hen) := by
  refine ⟨qk enum 1, ?_, fun α hα => ?_⟩
  · have := (truth enum hM hen isOrdF (fun _ => 1)).2 ⟨0, fun τ h => h⟩
    exact (s_isOrd _).1 this
  · show Th enum (.mem (2 * pidx enum hen α) 1)
    apply Th_ord enum hM hen
    rw [pidx_spec enum hen]; exact hα
end
end KM2

theorem part3 (M : SetModel) (hM : ZFBaseModel M) (hc : IsCountable M) :
    ∃ (N : SetModel) (emb : M.Carrier → N.Carrier),
      ZFBaseModel N ∧ IsElemEmb M N emb ∧ IsTopExt M N emb ∧ IsProperOrdExt M N emb ∧
      (∀ φ : SetForm, IsClosedAt 0 φ → (FOHolds M φ ↔ FOHolds N φ)) := by
  obtain ⟨enum, hen⟩ := hc
  have he := embN_elem enum hM hen
  have hend := embN_end enum hM hen
  obtain ⟨h1, h2, h3⟩ := part2 M _ _ hM he hend
  exact ⟨NM enum, embN enum hen, h1, he, h2, embN_proper enum hM hen, h3⟩

theorem main' : type_of% @OMA.S_mo_189000.main :=
  ⟨part1, part2, part3, part4⟩

end OMA.S_mo_189000.P

theorem OMA.solution : type_of% @OMA.S_mo_189000.main := OMA.S_mo_189000.P.main'
