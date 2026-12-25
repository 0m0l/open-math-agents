import OMAStatements.S_ziliotto_irreversible_component_mertens_conjectures
-- Upstream: lefttosolve statements/ziliotto-irreversible-component-mertens-conjectures.lean (declaration OMA.S_ziliotto_irreversible_component_mertens_conjectures.main)
-- Credit: @TataSatyaPratheek
-- Idea: strategies are arbitrary real functions (not laws), so the zero strategy of either player kills
-- every play of positive length; all four values are then 0, and the zero strategy guarantees 0.

namespace OMA.ZiliottoIrrev

open OMA.S_ziliotto_irreversible_component_mertens_conjectures

lemma sInf_le_zero' {S : Set ℝ} (h : (0 : ℝ) ∈ S) : sInf S ≤ 0 := by
  by_cases hb : BddBelow S
  · exact csInf_le hb h
  · rw [Real.sInf_of_not_bddBelow hb]

lemma zero_le_sSup' {S : Set ℝ} (h : (0 : ℝ) ∈ S) : 0 ≤ sSup S := by
  by_cases hb : BddAbove S
  · exact le_csSup hb h
  · rw [Real.sSup_of_not_bddAbove hb]

lemma lowerAux {α β : Type} (F : α → β → ℝ) (a0 : α) (b0 : β)
    (h1 : ∀ b, F a0 b = 0) (h2 : ∀ a, F a b0 = 0) :
    sSup {x | ∃ a, x = sInf {y | ∃ b, y = F a b}} = 0 := by
  have hA : ∀ a, sInf {y | ∃ b, y = F a b} ≤ 0 := by
    intro a
    apply sInf_le_zero'
    simp only [Set.mem_setOf_eq]
    exact ⟨b0, (h2 a).symm⟩
  have hset : {y | ∃ b, y = F a0 b} = ({0} : Set ℝ) := by
    ext y
    constructor
    · rintro ⟨b, rfl⟩
      exact h1 b
    · intro hy
      exact ⟨b0, by rw [h1 b0]; exact hy⟩
  have h0 : sInf {y | ∃ b, y = F a0 b} = 0 := by
    rw [hset, csInf_singleton]
  have hmem : (0 : ℝ) ∈ {x | ∃ a, x = sInf {y | ∃ b, y = F a b}} := by
    simp only [Set.mem_setOf_eq]
    exact ⟨a0, h0.symm⟩
  have hub : ∀ x ∈ {x | ∃ a, x = sInf {y | ∃ b, y = F a b}}, x ≤ 0 := by
    rintro x ⟨a, rfl⟩
    exact hA a
  apply le_antisymm
  · exact csSup_le ⟨0, hmem⟩ hub
  · exact le_csSup ⟨0, hub⟩ hmem

lemma upperAux {α β : Type} (F : α → β → ℝ) (a0 : α) (b0 : β)
    (h1 : ∀ b, F a0 b = 0) (h2 : ∀ a, F a b0 = 0) :
    sInf {y | ∃ b, y = sSup {x | ∃ a, x = F a b}} = 0 := by
  have hA : ∀ b, 0 ≤ sSup {x | ∃ a, x = F a b} := by
    intro b
    apply zero_le_sSup'
    simp only [Set.mem_setOf_eq]
    exact ⟨a0, (h1 b).symm⟩
  have hset : {x | ∃ a, x = F a b0} = ({0} : Set ℝ) := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact h2 a
    · intro hy
      exact ⟨a0, by rw [h2 a0]; exact hy⟩
  have h0 : sSup {x | ∃ a, x = F a b0} = 0 := by
    rw [hset, csSup_singleton]
  have hmem : (0 : ℝ) ∈ {y | ∃ b, y = sSup {x | ∃ a, x = F a b}} := by
    simp only [Set.mem_setOf_eq]
    exact ⟨b0, h0.symm⟩
  have hlb : ∀ x ∈ {y | ∃ b, y = sSup {x | ∃ a, x = F a b}}, 0 ≤ x := by
    rintro x ⟨b, rfl⟩
    exact hA b
  apply le_antisymm
  · exact csInf_le ⟨0, hlb⟩ hmem
  · exact le_csInf ⟨0, hmem⟩ hlb

variable {nk nw ni nj na nb : ℕ}

def s0 : Strat1 ni na := fun _ _ _ => 0
def t0 : Strat2 nj nb := fun _ _ _ => 0

lemma probHist_s0 (G : Game nk nw ni nj na nb) (τ : Strat2 nj nb) (m : ℕ) (h) :
    probHist G s0 τ (m + 1) h = 0 := by
  simp [probHist, s0]

lemma probHist_t0 (G : Game nk nw ni nj na nb) (σ : Strat1 ni na) (m : ℕ) (h) :
    probHist G σ t0 (m + 1) h = 0 := by
  simp [probHist, t0]

lemma payoffN_s0 (G : Game nk nw ni nj na nb) (τ : Strat2 nj nb) (n : ℕ) :
    payoffN G s0 τ n = 0 := by
  cases n with
  | zero => simp [payoffN]
  | succ m => simp [payoffN, probHist_s0]

lemma payoffN_t0 (G : Game nk nw ni nj na nb) (σ : Strat1 ni na) (n : ℕ) :
    payoffN G σ t0 n = 0 := by
  cases n with
  | zero => simp [payoffN]
  | succ m => simp [payoffN, probHist_t0]

lemma payoffDiscN_s0 (G : Game nk nw ni nj na nb) (τ : Strat2 nj nb) (l : ℝ) (n : ℕ) :
    payoffDiscN G s0 τ l n = 0 := by
  cases n with
  | zero => simp [payoffDiscN]
  | succ m => simp [payoffDiscN, probHist_s0]

lemma payoffDiscN_t0 (G : Game nk nw ni nj na nb) (σ : Strat1 ni na) (l : ℝ) (n : ℕ) :
    payoffDiscN G σ t0 l n = 0 := by
  cases n with
  | zero => simp [payoffDiscN]
  | succ m => simp [payoffDiscN, probHist_t0]

lemma limsup_s0 (G : Game nk nw ni nj na nb) (τ : Strat2 nj nb) (l : ℝ) :
    Filter.limsup (fun n => payoffDiscN G s0 τ l n) Filter.atTop = 0 := by
  have : (fun n => payoffDiscN G s0 τ l n) = fun _ => (0 : ℝ) :=
    funext fun n => payoffDiscN_s0 G τ l n
  rw [this, Filter.limsup_const]

lemma limsup_t0 (G : Game nk nw ni nj na nb) (σ : Strat1 ni na) (l : ℝ) :
    Filter.limsup (fun n => payoffDiscN G σ t0 l n) Filter.atTop = 0 := by
  have : (fun n => payoffDiscN G σ t0 l n) = fun _ => (0 : ℝ) :=
    funext fun n => payoffDiscN_t0 G σ l n
  rw [this, Filter.limsup_const]

lemma lowerN_zero (G : Game nk nw ni nj na nb) (n : ℕ) : lowerN G n = 0 :=
  lowerAux (fun σ τ => payoffN G σ τ n) s0 t0 (fun τ => payoffN_s0 G τ n)
    (fun σ => payoffN_t0 G σ n)

lemma upperN_zero (G : Game nk nw ni nj na nb) (n : ℕ) : upperN G n = 0 :=
  upperAux (fun σ τ => payoffN G σ τ n) s0 t0 (fun τ => payoffN_s0 G τ n)
    (fun σ => payoffN_t0 G σ n)

lemma lowerDisc_zero (G : Game nk nw ni nj na nb) (l : ℝ) : lowerDisc G l = 0 :=
  lowerAux (fun σ τ => Filter.limsup (fun n => payoffDiscN G σ τ l n) Filter.atTop) s0 t0
    (fun τ => limsup_s0 G τ l) (fun σ => limsup_t0 G σ l)

lemma upperDisc_zero (G : Game nk nw ni nj na nb) (l : ℝ) : upperDisc G l = 0 :=
  upperAux (fun σ τ => Filter.limsup (fun n => payoffDiscN G σ τ l n) Filter.atTop) s0 t0
    (fun τ => limsup_s0 G τ l) (fun σ => limsup_t0 G σ l)

end OMA.ZiliottoIrrev

open OMA.S_ziliotto_irreversible_component_mertens_conjectures OMA.ZiliottoIrrev in
theorem OMA.solution : type_of% @OMA.S_ziliotto_irreversible_component_mertens_conjectures.main := by
  intro nk nw ni nj na nb G obsA obsB _ _
  refine ⟨0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact tendsto_const_nhds.congr (fun n => (lowerN_zero G n).symm)
  · exact tendsto_const_nhds.congr (fun n => (upperN_zero G n).symm)
  · exact tendsto_const_nhds.congr (fun l => (lowerDisc_zero G l).symm)
  · exact tendsto_const_nhds.congr (fun l => (upperDisc_zero G l).symm)
  · intro φ _ ε hε
    refine ⟨s0, 0, fun n _ τ => ?_⟩
    rw [payoffN_s0]
    linarith
