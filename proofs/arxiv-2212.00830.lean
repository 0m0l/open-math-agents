import OMAStatements.S_arxiv_2212_00830

namespace OMA.Dis

open Topology Filter

open OMA.S_arxiv_2212_00830

def d3 (a b c d e f g h i : ℝ) : ℝ := a*e*i - a*f*h - b*d*i + b*f*g + c*d*h - c*e*g

theorem det4 (A : Matrix (Fin 4) (Fin 4) ℝ) : A.det =
    A 0 0 * d3 (A 1 1) (A 1 2) (A 1 3) (A 2 1) (A 2 2) (A 2 3) (A 3 1) (A 3 2) (A 3 3)
  - A 0 1 * d3 (A 1 0) (A 1 2) (A 1 3) (A 2 0) (A 2 2) (A 2 3) (A 3 0) (A 3 2) (A 3 3)
  + A 0 2 * d3 (A 1 0) (A 1 1) (A 1 3) (A 2 0) (A 2 1) (A 2 3) (A 3 0) (A 3 1) (A 3 3)
  - A 0 3 * d3 (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2) (A 3 0) (A 3 1) (A 3 2) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, d3, Fin.succAbove]
  ring

def cofF (A : Matrix (Fin 4) (Fin 4) ℝ) : Fin 4 → ℝ :=
  ![d3 (A 1 1) (A 1 2) (A 1 3) (A 2 1) (A 2 2) (A 2 3) (A 3 1) (A 3 2) (A 3 3),
   -d3 (A 1 0) (A 1 2) (A 1 3) (A 2 0) (A 2 2) (A 2 3) (A 3 0) (A 3 2) (A 3 3),
    d3 (A 1 0) (A 1 1) (A 1 3) (A 2 0) (A 2 1) (A 2 3) (A 3 0) (A 3 1) (A 3 3),
   -d3 (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2) (A 3 0) (A 3 1) (A 3 2)]

theorem cof_eq (A : Matrix (Fin 4) (Fin 4) ℝ) : cofactorVector A = cofF A := by
  funext a
  unfold cofactorVector
  rw [Matrix.cramer_apply, det4]
  fin_cases a <;>
  simp [cofF, d3]

def E : Finset (Fin 4 × Fin 4) := {(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)}

theorem entry_lt {h : Params E ℝ} {s : Signing E} {i j : Fin 4} (hij : i < j) (he : (i,j) ∈ E) :
    entry h s i j = if s ⟨(i,j),he⟩ then -h.2 ⟨(i,j),he⟩ else h.2 ⟨(i,j),he⟩ := by
  have h1 : min i j = i := min_eq_left hij.le
  have h2 : max i j = j := max_eq_right hij.le
  unfold entry
  rw [if_neg hij.ne]
  have : (min i j, max i j) = (i, j) := by rw [h1, h2]
  have key : ∀ (p : Fin 4 × Fin 4) (_ : p = (i,j)), (if hm : p ∈ E then
      (if s ⟨p,hm⟩ then -h.2 ⟨p,hm⟩ else h.2 ⟨p,hm⟩) else 0) =
      if s ⟨(i,j),he⟩ then -h.2 ⟨(i,j),he⟩ else h.2 ⟨(i,j),he⟩ := by
    rintro p rfl; simp [he]
  exact key _ this


def e01 : E := ⟨(0,1), by decide⟩
def e02 : E := ⟨(0,2), by decide⟩
def e03 : E := ⟨(0,3), by decide⟩
def e12 : E := ⟨(1,2), by decide⟩
def e13 : E := ⟨(1,3), by decide⟩
def e23 : E := ⟨(2,3), by decide⟩

def Tv : Bool → Bool → Bool → ℕ → ℤ
  | false, false, false, 0 => 0 | false, false, false, 1 => 3 | false, false, false, 2 => 2 | false, false, false, _ => 1
  | false, false, true, 0 => 1 | false, false, true, 1 => 1 | false, false, true, 2 => 2 | false, false, true, _ => 1
  | false, true, false, 0 => 1 | false, true, false, 1 => 2 | false, true, false, 2 => 1 | false, true, false, _ => 2
  | false, true, true, 0 => 1 | false, true, true, 1 => 2 | false, true, true, 2 => 1 | false, true, true, _ => 2
  | true, false, false, 0 => 1 | true, false, false, 1 => 2 | true, false, false, 2 => 3 | true, false, false, _ => 0
  | true, false, true, 0 => 1 | true, false, true, 1 => 2 | true, false, true, 2 => 1 | true, false, true, _ => 2
  | true, true, false, 0 => 1 | true, true, false, 1 => 1 | true, true, false, 2 => 2 | true, true, false, _ => 1
  | true, true, true, 0 => 2 | true, true, true, 1 => 1 | true, true, true, 2 => 0 | true, true, true, _ => 3

def TT (p : Signing E × Fin 4) : ℤ :=
  Tv (p.1 e12 ^^ p.1 e01 ^^ p.1 e02) (p.1 e13 ^^ p.1 e01 ^^ p.1 e03) (p.1 e23 ^^ p.1 e02 ^^ p.1 e03) p.2.val

theorem E_cases (e : E) : e = e01 ∨ e = e02 ∨ e = e03 ∨ e = e12 ∨ e = e13 ∨ e = e23 := by
  obtain ⟨p, hp⟩ := e
  simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [e01, e02, e03, e12, e13, e23]

def sigEquiv : (Bool × Bool × Bool × Bool × Bool × Bool) ≃ Signing E where
  toFun t := fun e => if e = e01 then t.1 else if e = e02 then t.2.1 else if e = e03 then t.2.2.1
    else if e = e12 then t.2.2.2.1 else if e = e13 then t.2.2.2.2.1 else t.2.2.2.2.2
  invFun s := (s e01, s e02, s e03, s e12, s e13, s e23)
  left_inv t := by
    obtain ⟨a, b, c, d, f, g⟩ := t
    simp [e01, e02, e03, e12, e13, e23]
  right_inv s := by
    funext e
    rcases E_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [e01, e02, e03, e12, e13, e23]

theorem card_transfer (P : Signing E × Fin 4 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
    (Finset.univ.filter fun q : (Bool × Bool × Bool × Bool × Bool × Bool) × Fin 4 =>
      P (sigEquiv q.1, q.2)).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr
    ((Equiv.prodCongr sigEquiv (Equiv.refl _)).subtypeEquiv (fun _ => Iff.rfl)).symm

theorem sE01 (t : Bool × Bool × Bool × Bool × Bool × Bool) : sigEquiv t e01 = t.1 := by
  simp [sigEquiv]
theorem sE02 (t : Bool × Bool × Bool × Bool × Bool × Bool) : sigEquiv t e02 = t.2.1 := by
  simp [sigEquiv, e01, e02]
theorem sE03 (t : Bool × Bool × Bool × Bool × Bool × Bool) : sigEquiv t e03 = t.2.2.1 := by
  simp [sigEquiv, e01, e02, e03]
theorem sE12 (t : Bool × Bool × Bool × Bool × Bool × Bool) : sigEquiv t e12 = t.2.2.2.1 := by
  simp [sigEquiv, e01, e02, e03, e12]
theorem sE13 (t : Bool × Bool × Bool × Bool × Bool × Bool) : sigEquiv t e13 = t.2.2.2.2.1 := by
  simp [sigEquiv, e01, e02, e03, e12, e13]
theorem sE23 (t : Bool × Bool × Bool × Bool × Bool × Bool) : sigEquiv t e23 = t.2.2.2.2.2 := by
  simp [sigEquiv, e01, e02, e03, e12, e13, e23]

theorem cnt1 : (Finset.univ.filter fun p : Signing E × Fin 4 => TT p = 1).card = 120 := by
  rw [card_transfer]
  simp only [TT, sE01, sE02, sE03, sE12, sE13, sE23, Finset.card_filter, Fintype.sum_prod_type,
    Fintype.sum_bool, Fin.sum_univ_four]
  decide
theorem cnt2 : (Finset.univ.filter fun p : Signing E × Fin 4 => TT p = 2).card = 88 := by
  rw [card_transfer]
  simp only [TT, sE01, sE02, sE03, sE12, sE13, sE23, Finset.card_filter, Fintype.sum_prod_type,
    Fintype.sum_bool, Fin.sum_univ_four]
  decide

def sg (b : Bool) (w : ℝ) : ℝ := if b then -w else w

theorem sg_gauge (a t1 t2 : Bool) (w : ℝ) :
    sg a w = sg t1 1 * sg t2 1 * sg (a ^^ t1 ^^ t2) w := by
  cases a <;> cases t1 <;> cases t2 <;> simp [sg]

theorem sg_sq (t : Bool) (w : ℝ) : w = sg t 1 * sg t 1 * w := by
  cases t <;> simp [sg]

theorem entry_diag (h : Params E ℝ) (s : Signing E) (i : Fin 4) : entry h s i i = h.1 i := by
  simp [entry]

theorem entry_symm (h : Params E ℝ) (s : Signing E) (i j : Fin 4) :
    entry h s i j = entry h s j i := by
  unfold entry
  rw [min_comm, max_comm]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [if_neg hij, if_neg (Ne.symm hij)]

section
variable (h : Params E ℝ) (s : Signing E)
theorem en01 : entry h s 0 1 = sg (s e01) (h.2 e01) := by rw [entry_lt (by decide) (by decide)]; rfl
theorem en02 : entry h s 0 2 = sg (s e02) (h.2 e02) := by rw [entry_lt (by decide) (by decide)]; rfl
theorem en03 : entry h s 0 3 = sg (s e03) (h.2 e03) := by rw [entry_lt (by decide) (by decide)]; rfl
theorem en12 : entry h s 1 2 = sg (s e12) (h.2 e12) := by rw [entry_lt (by decide) (by decide)]; rfl
theorem en13 : entry h s 1 3 = sg (s e13) (h.2 e13) := by rw [entry_lt (by decide) (by decide)]; rfl
theorem en23 : entry h s 2 3 = sg (s e23) (h.2 e23) := by rw [entry_lt (by decide) (by decide)]; rfl
theorem en10 : entry h s 1 0 = sg (s e01) (h.2 e01) := by rw [entry_symm, en01]
theorem en20 : entry h s 2 0 = sg (s e02) (h.2 e02) := by rw [entry_symm, en02]
theorem en30 : entry h s 3 0 = sg (s e03) (h.2 e03) := by rw [entry_symm, en03]
theorem en21 : entry h s 2 1 = sg (s e12) (h.2 e12) := by rw [entry_symm, en12]
theorem en31 : entry h s 3 1 = sg (s e13) (h.2 e13) := by rw [entry_symm, en13]
theorem en32 : entry h s 3 2 = sg (s e23) (h.2 e23) := by rw [entry_symm, en23]
end

theorem char_apply (h : Params E ℝ) (s : Signing E) (x : ℝ) (i j : Fin 4) :
    characteristic h s x i j = (if i = j then x else 0) - entry h s i j := by
  simp [characteristic, signedMatrix, Matrix.scalar_apply, Matrix.diagonal_apply]

def tt (s : Signing E) : Fin 4 → Bool := ![false, s e01, s e02, s e03]
def gs (s : Signing E) (i : Fin 4) : ℝ := sg (tt s i) 1
def red (s : Signing E) : Signing E := fun e => s e ^^ tt s e.1.1 ^^ tt s e.1.2

theorem gs_sq (s : Signing E) (i : Fin 4) : gs s i * gs s i = 1 := by
  unfold gs; cases tt s i <;> simp [sg]

theorem gauge_entry (h : Params E ℝ) (s : Signing E) (i j : Fin 4) :
    entry h s i j = gs s i * gs s j * entry h (red s) i j := by
  fin_cases i <;> fin_cases j <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, entry_diag, en01, en02, en03, en12, en13,
    en23, en10, en20, en30, en21, en31, en32, gs] <;>
  first | exact sg_sq _ _ | exact sg_gauge _ _ _ _ |
    (rw [mul_comm (sg (tt s _) 1) (sg (tt s _) 1)]; exact sg_gauge _ _ _ _)

theorem char_gauge (h : Params E ℝ) (s : Signing E) (x : ℝ) :
    characteristic h s x = Matrix.of fun i j => gs s i * gs s j * characteristic h (red s) x i j := by
  ext i j
  simp only [Matrix.of_apply, char_apply, gauge_entry h s i j]
  split_ifs with hij
  · subst hij; have := gs_sq s i; linear_combination (-x) * this
  · ring

theorem det_gauge (N : Matrix (Fin 4) (Fin 4) ℝ) (g : Fin 4 → ℝ) (hg : ∀ i, g i = 1 ∨ g i = -1) :
    (Matrix.of fun i j => g i * g j * N i j).det = N.det := by
  rw [det4, det4]
  simp only [Matrix.of_apply, d3]
  rcases hg 0 with h0 | h0 <;> rcases hg 1 with h1 | h1 <;> rcases hg 2 with h2 | h2 <;>
    rcases hg 3 with h3 | h3 <;> rw [h0, h1, h2, h3] <;> ring

theorem cof_gauge (N : Matrix (Fin 4) (Fin 4) ℝ) (g : Fin 4 → ℝ) (hg : ∀ i, g i = 1 ∨ g i = -1)
    (h0 : g 0 = 1) (a : Fin 4) : cofF (Matrix.of fun i j => g i * g j * N i j) a = g a * cofF N a := by
  have e0 : cofF (Matrix.of fun i j => g i * g j * N i j) 0 = g 0 * cofF N 0 := by
    simp only [cofF, Matrix.of_apply, d3, Matrix.cons_val_zero]
    rcases hg 1 with h1 | h1 <;> rcases hg 2 with h2 | h2 <;>
      rcases hg 3 with h3 | h3 <;> rw [h0, h1, h2, h3] <;> ring
  have e1 : cofF (Matrix.of fun i j => g i * g j * N i j) 1 = g 1 * cofF N 1 := by
    simp only [cofF, Matrix.of_apply, d3, Matrix.cons_val_one, Matrix.cons_val_zero]
    rcases hg 1 with h1 | h1 <;> rcases hg 2 with h2 | h2 <;>
      rcases hg 3 with h3 | h3 <;> rw [h0, h1, h2, h3] <;> ring
  have e2 : cofF (Matrix.of fun i j => g i * g j * N i j) 2 = g 2 * cofF N 2 := by
    simp only [cofF, Matrix.of_apply, d3]
    simp only [Matrix.cons_val]
    rcases hg 1 with h1 | h1 <;> rcases hg 2 with h2 | h2 <;>
      rcases hg 3 with h3 | h3 <;> rw [h0, h1, h2, h3] <;> ring
  have e3 : cofF (Matrix.of fun i j => g i * g j * N i j) 3 = g 3 * cofF N 3 := by
    simp only [cofF, Matrix.of_apply, d3]
    simp only [Matrix.cons_val]
    rcases hg 1 with h1 | h1 <;> rcases hg 2 with h2 | h2 <;>
      rcases hg 3 with h3 | h3 <;> rw [h0, h1, h2, h3] <;> ring
  fin_cases a
  · exact e0
  · exact e1
  · exact e2
  · exact e3

theorem gs_pm (s : Signing E) (i : Fin 4) : gs s i = 1 ∨ gs s i = -1 := by
  unfold gs; cases tt s i <;> simp [sg]

theorem gs0 (s : Signing E) : gs s 0 = 1 := by simp [gs, tt, sg]

theorem det_char_gauge (h : Params E ℝ) (s : Signing E) (x : ℝ) :
    (characteristic h s x).det = (characteristic h (red s) x).det := by
  rw [char_gauge]; exact det_gauge _ _ (gs_pm s)

theorem surplus_gauge (h : Params E ℝ) (s : Signing E) (k : Fin 4) (x : ℝ) :
    surplus h s k x = surplus h (red s) k x := by
  unfold surplus
  simp only [cof_eq]
  rw [char_gauge h s x]
  congr 3
  apply Finset.filter_congr
  intro e _
  rw [cof_gauge _ _ (gs_pm s) (gs0 s), cof_gauge _ _ (gs_pm s) (gs0 s), gauge_entry h s]
  have ha := gs_sq s e.1.1
  have hb := gs_sq s e.1.2
  rw [show gs s e.1.1 * cofF (characteristic h (red s) x) e.1.1 *
      (gs s e.1.1 * gs s e.1.2 * entry h (red s) e.1.1 e.1.2) *
      (gs s e.1.2 * cofF (characteristic h (red s) x) e.1.2) =
      (gs s e.1.1 * gs s e.1.1) * (gs s e.1.2 * gs s e.1.2) * (cofF (characteristic h (red s) x) e.1.1 *
      entry h (red s) e.1.1 e.1.2 * cofF (characteristic h (red s) x) e.1.2) by ring, ha, hb,
      one_mul, one_mul]

theorem cont_entry (s : Signing E) (i j : Fin 4) : Continuous fun h : Params E ℝ => entry h s i j := by
  unfold entry
  by_cases hij : i = j
  · simp only [hij, if_true]; fun_prop
  · simp only [hij, if_false]
    by_cases he : (min i j, max i j) ∈ E
    · simp only [he, dif_pos]
      by_cases hs : s ⟨_, he⟩ = true
      · simp only [hs, if_true]; fun_prop
      · simp only [Bool.not_eq_true] at hs; simp only [hs, Bool.false_eq_true, if_false]; fun_prop
    · simp only [he, dif_neg, not_false_eq_true]; fun_prop

theorem cont_char (s : Signing E) : Continuous fun z : Params E ℝ × ℝ => characteristic z.1 s z.2 := by
  apply continuous_pi; intro i; apply continuous_pi; intro j
  simp only [char_apply]
  have hc : Continuous fun z : Params E ℝ × ℝ => entry z.1 s i j := (cont_entry s i j).comp continuous_fst
  by_cases hij : i = j
  · simp only [hij, if_true]; exact continuous_snd.sub (by simpa [hij] using hc)
  · simp only [hij, if_false]; exact continuous_const.sub hc

theorem cont_cofF {X : Type} [TopologicalSpace X] (F : X → Matrix (Fin 4) (Fin 4) ℝ)
    (hF : Continuous F) (a : Fin 4) : Continuous fun z => cofF (F z) a := by
  fin_cases a <;> simp only [cofF, d3] <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;> fun_prop

theorem ivt_sign (f : ℝ → ℝ) (hf : Continuous f) (l u : ℝ) (hlu : l ≤ u) (h : f l * f u < 0) :
    ∃ z ∈ Set.Icc l u, f z = 0 := by
  by_cases hl : f l ≤ 0
  · have hu : 0 ≤ f u := by
      by_contra hu; have hu' := lt_of_not_ge hu; nlinarith
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hlu hf.continuousOn ⟨hl, hu⟩
    exact ⟨z, hz, hz0⟩
  · have hl := lt_of_not_ge hl
    have hu : f u ≤ 0 := by
      by_contra hu; have hu' := lt_of_not_ge hu; nlinarith
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hlu hf.continuousOn ⟨hu, hl.le⟩
    exact ⟨z, hz, hz0⟩

theorem root_loc (A : Matrix (Fin 4) (Fin 4) ℝ) (ρ : Fin 4 → ℝ) (hρ : StrictMono ρ)
    (h0 : ∀ k, (Matrix.scalar (Fin 4) (ρ k) - A).det = 0) (l u : Fin 4 → ℝ)
    (hlu : ∀ k, l k ≤ u k) (hord : ∀ k : Fin 3, u k.castSucc < l k.succ)
    (hs : ∀ k, (Matrix.scalar (Fin 4) (l k) - A).det * (Matrix.scalar (Fin 4) (u k) - A).det < 0) :
    ∀ k, ρ k ∈ Set.Icc (l k) (u k) := by
  set p := A.charpoly
  have hev : ∀ t, (Matrix.scalar (Fin 4) t - A).det = p.eval t := fun t => (Matrix.eval_charpoly A t).symm
  have hp0 : p ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hdeg : p.natDegree = 4 := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hcont : Continuous fun t => p.eval t := p.continuous
  have hz : ∀ k, ∃ z ∈ Set.Icc (l k) (u k), p.eval z = 0 := fun k =>
    ivt_sign _ hcont _ _ (hlu k) (by rw [← hev, ← hev]; exact hs k)
  choose z hzI hz0 using hz
  have hzm : StrictMono z := Fin.strictMono_iff_lt_succ.2 (fun k =>
    lt_of_le_of_lt (hzI _).2 (lt_of_lt_of_le (hord k) (hzI _).1))
  set Z := p.roots.toFinset
  have hZ : Z.card ≤ 4 := (Multiset.toFinset_card_le _).trans (hdeg ▸ Polynomial.card_roots' p)
  have mem : ∀ t, p.eval t = 0 → t ∈ Z := fun t ht =>
    Multiset.mem_toFinset.2 ((Polynomial.mem_roots hp0).2 ht)
  have key : ∀ f : Fin 4 → ℝ, StrictMono f → (∀ k, p.eval (f k) = 0) → Finset.univ.image f = Z := by
    intro f hf hf0
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 ht
      exact mem _ (hf0 k)
    · rw [Finset.card_image_of_injective _ hf.injective]; simpa using hZ
  have h1 := key ρ hρ (fun k => by rw [← hev]; exact h0 k)
  have h2 := key z hzm hz0
  have hrange : Set.range ρ = Set.range z := by
    have := congrArg (fun S : Finset ℝ => (S : Set ℝ)) (h1.trans h2.symm)
    simpa [Finset.coe_image] using this
  have hemb : OrderEmbedding.ofStrictMono ρ hρ = OrderEmbedding.ofStrictMono z hzm :=
    OrderEmbedding.range_inj.1 (by simpa using hrange)
  intro k
  have hk : ρ k = z k := congrArg (fun F : Fin 4 ↪o ℝ => F k) hemb
  rw [hk]; exact hzI k

def W (p : Fin 4 × Fin 4) : ℝ :=
  if p = (0,1) then -3 else if p = (0,2) then -1 else if p = (0,3) then -2 else
  if p = (1,2) then -1 else if p = (1,3) then -1 else -3

def hs : Params E ℝ := (![0, -3, -3, 0], fun e => W e.1)

theorem hsv : hs.2 e01 = -3 ∧ hs.2 e02 = -1 ∧ hs.2 e03 = -2 ∧ hs.2 e12 = -1 ∧ hs.2 e13 = -1 ∧
    hs.2 e23 = -3 := by
  simp [hs, W, e01, e02, e03, e12, e13, e23]

theorem hsd : hs.1 0 = 0 ∧ hs.1 1 = -3 ∧ hs.1 2 = -3 ∧ hs.1 3 = 0 := by
  simp [hs]

noncomputable section

def qrt (c0 c1 c2 c3 c4 x : ℝ) : ℝ := c0 + c1*x + c2*x^2 + c3*x^3 + c4*x^4
def cub (c0 c1 c2 c3 x : ℝ) : ℝ := c0 + c1*x + c2*x^2 + c3*x^3
def detP : Bool → Bool → Bool → ℝ → ℝ
  | false, false, false => qrt (64:ℝ) ((-48):ℝ) ((-16):ℝ) (6:ℝ) (1:ℝ)
  | false, false, true => qrt (100:ℝ) ((-84):ℝ) ((-16):ℝ) (6:ℝ) (1:ℝ)
  | false, true, false => qrt (36:ℝ) ((-84):ℝ) ((-16):ℝ) (6:ℝ) (1:ℝ)
  | false, true, true => qrt (0:ℝ) ((-96):ℝ) ((-16):ℝ) (6:ℝ) (1:ℝ)
  | true, false, false => qrt (144:ℝ) ((-72):ℝ) ((-16):ℝ) (6:ℝ) (1:ℝ)
  | true, false, true => qrt (36:ℝ) ((-84):ℝ) ((-16):ℝ) (6:ℝ) (1:ℝ)
  | true, true, false => qrt (100:ℝ) ((-84):ℝ) ((-16):ℝ) (6:ℝ) (1:ℝ)
  | true, true, true => qrt ((-80):ℝ) ((-120):ℝ) ((-16):ℝ) (6:ℝ) (1:ℝ)
def cofP : Bool → Bool → Bool → Fin 4 → ℝ → ℝ
  | false, false, false => ![cub ((-24):ℝ) ((-2):ℝ) (6:ℝ) (1:ℝ), cub (24:ℝ) ((-6):ℝ) ((-3):ℝ) (0:ℝ), cub (8:ℝ) (6:ℝ) ((-1):ℝ) (0:ℝ), cub ((-8):ℝ) ((-6):ℝ) ((-2):ℝ) (0:ℝ)]
  | false, false, true => ![cub ((-36):ℝ) ((-2):ℝ) (6:ℝ) (1:ℝ), cub (42:ℝ) ((-6):ℝ) ((-3):ℝ) (0:ℝ), cub ((-10):ℝ) ((-6):ℝ) ((-1):ℝ) (0:ℝ), cub ((-8):ℝ) ((-12):ℝ) ((-2):ℝ) (0:ℝ)]
  | false, true, false => ![cub ((-36):ℝ) ((-2):ℝ) (6:ℝ) (1:ℝ), cub (18:ℝ) ((-10):ℝ) ((-3):ℝ) (0:ℝ), cub (30:ℝ) (6:ℝ) ((-1):ℝ) (0:ℝ), cub ((-24):ℝ) ((-12):ℝ) ((-2):ℝ) (0:ℝ)]
  | false, true, true => ![cub ((-24):ℝ) ((-2):ℝ) (6:ℝ) (1:ℝ), cub (24:ℝ) ((-10):ℝ) ((-3):ℝ) (0:ℝ), cub ((-24):ℝ) ((-6):ℝ) ((-1):ℝ) (0:ℝ), cub ((-24):ℝ) ((-18):ℝ) ((-2):ℝ) (0:ℝ)]
  | true, false, false => ![cub ((-36):ℝ) ((-2):ℝ) (6:ℝ) (1:ℝ), cub (36:ℝ) ((-8):ℝ) ((-3):ℝ) (0:ℝ), cub (12:ℝ) (0:ℝ) ((-1):ℝ) (0:ℝ), cub (12:ℝ) ((-6):ℝ) ((-2):ℝ) (0:ℝ)]
  | true, false, true => ![cub ((-24):ℝ) ((-2):ℝ) (6:ℝ) (1:ℝ), cub (30:ℝ) ((-8):ℝ) ((-3):ℝ) (0:ℝ), cub ((-6):ℝ) ((-12):ℝ) ((-1):ℝ) (0:ℝ), cub ((-24):ℝ) ((-12):ℝ) ((-2):ℝ) (0:ℝ)]
  | true, true, false => ![cub ((-24):ℝ) ((-2):ℝ) (6:ℝ) (1:ℝ), cub (30:ℝ) ((-12):ℝ) ((-3):ℝ) (0:ℝ), cub (26:ℝ) (0:ℝ) ((-1):ℝ) (0:ℝ), cub ((-8):ℝ) ((-12):ℝ) ((-2):ℝ) (0:ℝ)]
  | true, true, true => ![cub ((-36):ℝ) ((-2):ℝ) (6:ℝ) (1:ℝ), cub (12:ℝ) ((-12):ℝ) ((-3):ℝ) (0:ℝ), cub ((-28):ℝ) ((-12):ℝ) ((-1):ℝ) (0:ℝ), cub ((-44):ℝ) ((-18):ℝ) ((-2):ℝ) (0:ℝ)]
def Mid : Bool → Bool → Bool → Fin 4 → ℝ
  | false, false, false => ![((-3734559:ℝ)/524288), ((-2965821:ℝ)/1048576), ((588831:ℝ)/524288), ((2965821:ℝ)/1048576)]
  | false, false, true => ![((-2954591:ℝ)/524288), ((-1270329:ℝ)/262144), ((1127211:ℝ)/1048576), ((3571831:ℝ)/1048576)]
  | false, true, false => ![((-3286551:ℝ)/524288), ((-2015453:ℝ)/524288), ((26389:ℝ)/65536), ((486291:ℝ)/131072)]
  | false, true, true => ![((-6):ℝ), ((-4):ℝ), (0:ℝ), (4:ℝ)]
  | true, false, false => ![((-6):ℝ), ((-4829271:ℝ)/1048576), (2:ℝ), ((2732119:ℝ)/1048576)]
  | true, false, true => ![((-3286551:ℝ)/524288), ((-2015453:ℝ)/524288), ((26389:ℝ)/65536), ((486291:ℝ)/131072)]
  | true, true, false => ![((-2954591:ℝ)/524288), ((-1270329:ℝ)/262144), ((1127211:ℝ)/1048576), ((3571831:ℝ)/1048576)]
  | true, true, true => ![((-5490415:ℝ)/1048576), ((-2344687:ℝ)/524288), ((-801041:ℝ)/1048576), ((2344687:ℝ)/524288)]
def Tau : Bool → Bool → Bool → Fin 4 → ℝ
  | false, false, false => ![(1:ℝ), ((-1):ℝ), (1:ℝ), ((-1):ℝ)]
  | false, false, true => ![(1:ℝ), ((-1):ℝ), (1:ℝ), ((-1):ℝ)]
  | false, true, false => ![(1:ℝ), ((-1):ℝ), (1:ℝ), ((-1):ℝ)]
  | false, true, true => ![(1:ℝ), ((-1):ℝ), (1:ℝ), ((-1):ℝ)]
  | true, false, false => ![(1:ℝ), ((-1):ℝ), (1:ℝ), ((-1):ℝ)]
  | true, false, true => ![(1:ℝ), ((-1):ℝ), (1:ℝ), ((-1):ℝ)]
  | true, true, false => ![(1:ℝ), ((-1):ℝ), (1:ℝ), ((-1):ℝ)]
  | true, true, true => ![(1:ℝ), ((-1):ℝ), (1:ℝ), ((-1):ℝ)]
def Sig : Bool → Bool → Bool → Fin 4 → Fin 4 → Bool
  | false, false, false => ![![true, true, true, true], ![false, false, true, true], ![true, false, false, true], ![false, true, false, true]]
  | false, false, true => ![![true, true, true, true], ![false, false, true, false], ![true, false, true, true], ![false, true, true, true]]
  | false, true, false => ![![true, true, true, true], ![false, false, true, true], ![true, false, false, true], ![false, true, false, true]]
  | false, true, true => ![![true, true, true, false], ![false, false, true, false], ![true, false, true, true], ![false, true, true, true]]
  | true, false, false => ![![true, true, true, true], ![false, false, true, true], ![true, false, false, true], ![false, true, false, true]]
  | true, false, true => ![![true, true, false, true], ![false, false, false, true], ![true, false, true, true], ![false, true, true, true]]
  | true, true, false => ![![true, false, true, true], ![false, false, false, false], ![true, false, false, true], ![false, true, false, true]]
  | true, true, true => ![![true, true, false, true], ![false, false, false, true], ![true, false, true, true], ![false, true, true, true]]

theorem polys (r : Signing E) (h1 : r e01 = false) (h2 : r e02 = false) (h3 : r e03 = false) (x : ℝ) :
    (characteristic hs r x).det = detP (r e12) (r e13) (r e23) x ∧
    ∀ a, cofF (characteristic hs r x) a = cofP (r e12) (r e13) (r e23) a x := by
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hsv
  obtain ⟨d0, d1, d2, d3', d4⟩ := And.intro hsd.1 (And.intro hsd.2.1 (And.intro hsd.2.2.1
    (And.intro hsd.2.2.2 True.intro)))
  rw [det4]
  simp only [cofF]
  simp only [char_apply, entry_diag, en01, en02, en03, en12, en13, en23, en10, en20, en30, en21,
    en31, en32, h1, h2, h3, w1, w2, w3, w4, w5, w6, d0, d1, d2, d3']
  generalize r e12 = b0
  generalize r e13 = b1
  generalize r e23 = b2
  constructor
  · cases b0 <;> cases b1 <;> cases b2 <;> simp [detP, qrt, sg, d3] <;> ring
  · intro a
    fin_cases a <;> cases b0 <;> cases b1 <;> cases b2 <;> simp [cofP, cub, sg, d3] <;> ring

theorem Tau_eq (b0 b1 b2 : Bool) : Tau b0 b1 b2 = ![1, -1, 1, -1] := by
  cases b0 <;> cases b1 <;> cases b2 <;> simp [Tau]

theorem F1 (b0 b1 b2 : Bool) (k : Fin 4) :
    0 < Tau b0 b1 b2 k * detP b0 b1 b2 (Mid b0 b1 b2 k - 1/16384) ∧
    Tau b0 b1 b2 k * detP b0 b1 b2 (Mid b0 b1 b2 k + 1/16384) < 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> fin_cases k <;> norm_num [Tau, Mid, detP, qrt]

theorem F3 (b0 b1 b2 : Bool) (k : Fin 3) :
    Mid b0 b1 b2 k.castSucc + 1/16384 < Mid b0 b1 b2 k.succ - 1/16384 := by
  cases b0 <;> cases b1 <;> cases b2 <;> fin_cases k <;> simp [Mid] <;> norm_num

def δ : ℝ := 1/16384

theorem cub_bound (c0 c1 c2 c3 m d σ x : ℝ) (hσ : σ = 1 ∨ σ = -1) (hd : 0 ≤ d)
    (hx : x ∈ Set.Icc (m - d) (m + d))
    (h : d * (|c1| + |c2| * (2 * |m| + d) + |c3| * (3 * (m * m) + 3 * |m| * d + d * d)) <
      σ * cub c0 c1 c2 c3 m) : 0 < σ * cub c0 c1 c2 c3 x := by
  obtain ⟨hx1, hx2⟩ := hx
  set t := x - m with ht
  have htd : |t| ≤ d := abs_le.2 ⟨by linarith, by linarith⟩
  have hQ : |c1 + c2 * (2 * m + t) + c3 * (3 * (m * m) + 3 * m * t + t * t)| ≤
      |c1| + |c2| * (2 * |m| + d) + |c3| * (3 * (m * m) + 3 * |m| * d + d * d) := by
    have a1 : |2 * m + t| ≤ 2 * |m| + d := by
      calc |2 * m + t| ≤ |2 * m| + |t| := abs_add_le _ _
        _ ≤ 2 * |m| + d := by rw [abs_mul]; norm_num; linarith
    have a2 : |3 * (m * m) + 3 * m * t + t * t| ≤ 3 * (m * m) + 3 * |m| * d + d * d := by
      calc |3 * (m * m) + 3 * m * t + t * t| ≤ |3 * (m * m) + 3 * m * t| + |t * t| := abs_add_le _ _
        _ ≤ |3 * (m * m)| + |3 * m * t| + |t * t| := by gcongr; exact abs_add_le _ _
        _ ≤ 3 * (m * m) + 3 * |m| * d + d * d := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
          have hm := abs_nonneg m
          have ht0 := abs_nonneg t
          have : |m| * |m| = m * m := by rw [← abs_mul, abs_mul_self]
          norm_num
          nlinarith [mul_le_mul_of_nonneg_left htd hm, mul_le_mul htd htd ht0 hd]
    calc _ ≤ |c1 + c2 * (2 * m + t)| + |c3 * (3 * (m * m) + 3 * m * t + t * t)| := abs_add_le _ _
      _ ≤ |c1| + |c2 * (2 * m + t)| + |c3 * (3 * (m * m) + 3 * m * t + t * t)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ _ := by
          rw [abs_mul, abs_mul]
          gcongr
  have hdiff : cub c0 c1 c2 c3 x - cub c0 c1 c2 c3 m =
      t * (c1 + c2 * (2 * m + t) + c3 * (3 * (m * m) + 3 * m * t + t * t)) := by
    simp only [cub, ht]; ring
  have hb : |σ * (cub c0 c1 c2 c3 x - cub c0 c1 c2 c3 m)| ≤
      d * (|c1| + |c2| * (2 * |m| + d) + |c3| * (3 * (m * m) + 3 * |m| * d + d * d)) := by
    rw [hdiff, abs_mul, abs_mul]
    have : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [this, one_mul]
    exact mul_le_mul htd hQ (abs_nonneg _) hd
  have := (abs_le.1 hb).1
  nlinarith

theorem sg_pm (b : Bool) : sg b 1 = 1 ∨ sg b 1 = -1 := by cases b <;> simp [sg]

theorem F2_0_0_0 : ∀ x ∈ Set.Icc (Mid false false false 0 - δ) (Mid false false false 0 + δ),
    0 < sg (Sig false false false 0 0) 1 * cofP false false false 0 x := by
  intro x hx
  have e : cofP false false false 0 x = cub (-24:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid false false false 0 = ((-3734559:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false false false 0 0) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_0_0_1 : ∀ x ∈ Set.Icc (Mid false false false 0 - δ) (Mid false false false 0 + δ),
    0 < sg (Sig false false false 0 1) 1 * cofP false false false 1 x := by
  intro x hx
  have e : cofP false false false 1 x = cub (24:ℝ) (-6:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false false 0 = ((-3734559:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false false false 0 1) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_0_0_2 : ∀ x ∈ Set.Icc (Mid false false false 0 - δ) (Mid false false false 0 + δ),
    0 < sg (Sig false false false 0 2) 1 * cofP false false false 2 x := by
  intro x hx
  have e : cofP false false false 2 x = cub (8:ℝ) (6:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false false 0 = ((-3734559:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false false false 0 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_0_0_3 : ∀ x ∈ Set.Icc (Mid false false false 0 - δ) (Mid false false false 0 + δ),
    0 < sg (Sig false false false 0 3) 1 * cofP false false false 3 x := by
  intro x hx
  have e : cofP false false false 3 x = cub (-8:ℝ) (-6:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false false 0 = ((-3734559:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false false false 0 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_0_1_0 : ∀ x ∈ Set.Icc (Mid false false false 1 - δ) (Mid false false false 1 + δ),
    0 < sg (Sig false false false 1 0) 1 * cofP false false false 0 x := by
  intro x hx
  have e : cofP false false false 0 x = cub (-24:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid false false false 1 = ((-2965821:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig false false false 1 0) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_0_1_1 : ∀ x ∈ Set.Icc (Mid false false false 1 - δ) (Mid false false false 1 + δ),
    0 < sg (Sig false false false 1 1) 1 * cofP false false false 1 x := by
  intro x hx
  have e : cofP false false false 1 x = cub (24:ℝ) (-6:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false false 1 = ((-2965821:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig false false false 1 1) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_0_1_2 : ∀ x ∈ Set.Icc (Mid false false false 1 - δ) (Mid false false false 1 + δ),
    0 < sg (Sig false false false 1 2) 1 * cofP false false false 2 x := by
  intro x hx
  have e : cofP false false false 2 x = cub (8:ℝ) (6:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false false 1 = ((-2965821:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig false false false 1 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_0_1_3 : ∀ x ∈ Set.Icc (Mid false false false 1 - δ) (Mid false false false 1 + δ),
    0 < sg (Sig false false false 1 3) 1 * cofP false false false 3 x := by
  intro x hx
  have e : cofP false false false 3 x = cub (-8:ℝ) (-6:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false false 1 = ((-2965821:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig false false false 1 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_0_2_0 : ∀ x ∈ Set.Icc (Mid false false false 2 - δ) (Mid false false false 2 + δ),
    0 < sg (Sig false false false 2 0) 1 * cofP false false false 0 x := by
  intro x hx
  have e : cofP false false false 0 x = cub (-24:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid false false false 2 = ((588831:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false false false 2 0) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_0_2_1 : ∀ x ∈ Set.Icc (Mid false false false 2 - δ) (Mid false false false 2 + δ),
    0 < sg (Sig false false false 2 1) 1 * cofP false false false 1 x := by
  intro x hx
  have e : cofP false false false 1 x = cub (24:ℝ) (-6:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false false 2 = ((588831:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false false false 2 1) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_0_2_2 : ∀ x ∈ Set.Icc (Mid false false false 2 - δ) (Mid false false false 2 + δ),
    0 < sg (Sig false false false 2 2) 1 * cofP false false false 2 x := by
  intro x hx
  have e : cofP false false false 2 x = cub (8:ℝ) (6:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false false 2 = ((588831:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false false false 2 2) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_0_2_3 : ∀ x ∈ Set.Icc (Mid false false false 2 - δ) (Mid false false false 2 + δ),
    0 < sg (Sig false false false 2 3) 1 * cofP false false false 3 x := by
  intro x hx
  have e : cofP false false false 3 x = cub (-8:ℝ) (-6:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false false 2 = ((588831:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false false false 2 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_0_3_0 : ∀ x ∈ Set.Icc (Mid false false false 3 - δ) (Mid false false false 3 + δ),
    0 < sg (Sig false false false 3 0) 1 * cofP false false false 0 x := by
  intro x hx
  have e : cofP false false false 0 x = cub (-24:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid false false false 3 = ((2965821:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig false false false 3 0) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_0_3_1 : ∀ x ∈ Set.Icc (Mid false false false 3 - δ) (Mid false false false 3 + δ),
    0 < sg (Sig false false false 3 1) 1 * cofP false false false 1 x := by
  intro x hx
  have e : cofP false false false 1 x = cub (24:ℝ) (-6:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false false 3 = ((2965821:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig false false false 3 1) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_0_3_2 : ∀ x ∈ Set.Icc (Mid false false false 3 - δ) (Mid false false false 3 + δ),
    0 < sg (Sig false false false 3 2) 1 * cofP false false false 2 x := by
  intro x hx
  have e : cofP false false false 2 x = cub (8:ℝ) (6:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false false 3 = ((2965821:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig false false false 3 2) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_0_3_3 : ∀ x ∈ Set.Icc (Mid false false false 3 - δ) (Mid false false false 3 + δ),
    0 < sg (Sig false false false 3 3) 1 * cofP false false false 3 x := by
  intro x hx
  have e : cofP false false false 3 x = cub (-8:ℝ) (-6:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false false 3 = ((2965821:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig false false false 3 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_1_0_0 : ∀ x ∈ Set.Icc (Mid false false true 0 - δ) (Mid false false true 0 + δ),
    0 < sg (Sig false false true 0 0) 1 * cofP false false true 0 x := by
  intro x hx
  have e : cofP false false true 0 x = cub (-36:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid false false true 0 = ((-2954591:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false false true 0 0) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_1_0_1 : ∀ x ∈ Set.Icc (Mid false false true 0 - δ) (Mid false false true 0 + δ),
    0 < sg (Sig false false true 0 1) 1 * cofP false false true 1 x := by
  intro x hx
  have e : cofP false false true 1 x = cub (42:ℝ) (-6:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false true 0 = ((-2954591:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false false true 0 1) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_1_0_2 : ∀ x ∈ Set.Icc (Mid false false true 0 - δ) (Mid false false true 0 + δ),
    0 < sg (Sig false false true 0 2) 1 * cofP false false true 2 x := by
  intro x hx
  have e : cofP false false true 2 x = cub (-10:ℝ) (-6:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false true 0 = ((-2954591:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false false true 0 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_1_0_3 : ∀ x ∈ Set.Icc (Mid false false true 0 - δ) (Mid false false true 0 + δ),
    0 < sg (Sig false false true 0 3) 1 * cofP false false true 3 x := by
  intro x hx
  have e : cofP false false true 3 x = cub (-8:ℝ) (-12:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false true 0 = ((-2954591:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false false true 0 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_1_1_0 : ∀ x ∈ Set.Icc (Mid false false true 1 - δ) (Mid false false true 1 + δ),
    0 < sg (Sig false false true 1 0) 1 * cofP false false true 0 x := by
  intro x hx
  have e : cofP false false true 0 x = cub (-36:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid false false true 1 = ((-1270329:ℝ)/262144) := by simp [Mid]
  have hs : sg (Sig false false true 1 0) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_1_1_1 : ∀ x ∈ Set.Icc (Mid false false true 1 - δ) (Mid false false true 1 + δ),
    0 < sg (Sig false false true 1 1) 1 * cofP false false true 1 x := by
  intro x hx
  have e : cofP false false true 1 x = cub (42:ℝ) (-6:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false true 1 = ((-1270329:ℝ)/262144) := by simp [Mid]
  have hs : sg (Sig false false true 1 1) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_1_1_2 : ∀ x ∈ Set.Icc (Mid false false true 1 - δ) (Mid false false true 1 + δ),
    0 < sg (Sig false false true 1 2) 1 * cofP false false true 2 x := by
  intro x hx
  have e : cofP false false true 2 x = cub (-10:ℝ) (-6:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false true 1 = ((-1270329:ℝ)/262144) := by simp [Mid]
  have hs : sg (Sig false false true 1 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_1_1_3 : ∀ x ∈ Set.Icc (Mid false false true 1 - δ) (Mid false false true 1 + δ),
    0 < sg (Sig false false true 1 3) 1 * cofP false false true 3 x := by
  intro x hx
  have e : cofP false false true 3 x = cub (-8:ℝ) (-12:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false true 1 = ((-1270329:ℝ)/262144) := by simp [Mid]
  have hs : sg (Sig false false true 1 3) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_1_2_0 : ∀ x ∈ Set.Icc (Mid false false true 2 - δ) (Mid false false true 2 + δ),
    0 < sg (Sig false false true 2 0) 1 * cofP false false true 0 x := by
  intro x hx
  have e : cofP false false true 0 x = cub (-36:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid false false true 2 = ((1127211:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig false false true 2 0) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_1_2_1 : ∀ x ∈ Set.Icc (Mid false false true 2 - δ) (Mid false false true 2 + δ),
    0 < sg (Sig false false true 2 1) 1 * cofP false false true 1 x := by
  intro x hx
  have e : cofP false false true 1 x = cub (42:ℝ) (-6:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false true 2 = ((1127211:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig false false true 2 1) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_1_2_2 : ∀ x ∈ Set.Icc (Mid false false true 2 - δ) (Mid false false true 2 + δ),
    0 < sg (Sig false false true 2 2) 1 * cofP false false true 2 x := by
  intro x hx
  have e : cofP false false true 2 x = cub (-10:ℝ) (-6:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false true 2 = ((1127211:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig false false true 2 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_1_2_3 : ∀ x ∈ Set.Icc (Mid false false true 2 - δ) (Mid false false true 2 + δ),
    0 < sg (Sig false false true 2 3) 1 * cofP false false true 3 x := by
  intro x hx
  have e : cofP false false true 3 x = cub (-8:ℝ) (-12:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false true 2 = ((1127211:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig false false true 2 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_1_3_0 : ∀ x ∈ Set.Icc (Mid false false true 3 - δ) (Mid false false true 3 + δ),
    0 < sg (Sig false false true 3 0) 1 * cofP false false true 0 x := by
  intro x hx
  have e : cofP false false true 0 x = cub (-36:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid false false true 3 = ((3571831:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig false false true 3 0) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_1_3_1 : ∀ x ∈ Set.Icc (Mid false false true 3 - δ) (Mid false false true 3 + δ),
    0 < sg (Sig false false true 3 1) 1 * cofP false false true 1 x := by
  intro x hx
  have e : cofP false false true 1 x = cub (42:ℝ) (-6:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false true 3 = ((3571831:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig false false true 3 1) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_1_3_2 : ∀ x ∈ Set.Icc (Mid false false true 3 - δ) (Mid false false true 3 + δ),
    0 < sg (Sig false false true 3 2) 1 * cofP false false true 2 x := by
  intro x hx
  have e : cofP false false true 2 x = cub (-10:ℝ) (-6:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false true 3 = ((3571831:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig false false true 3 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_1_3_3 : ∀ x ∈ Set.Icc (Mid false false true 3 - δ) (Mid false false true 3 + δ),
    0 < sg (Sig false false true 3 3) 1 * cofP false false true 3 x := by
  intro x hx
  have e : cofP false false true 3 x = cub (-8:ℝ) (-12:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false false true 3 = ((3571831:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig false false true 3 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_2_0_0 : ∀ x ∈ Set.Icc (Mid false true false 0 - δ) (Mid false true false 0 + δ),
    0 < sg (Sig false true false 0 0) 1 * cofP false true false 0 x := by
  intro x hx
  have e : cofP false true false 0 x = cub (-36:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid false true false 0 = ((-3286551:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false true false 0 0) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_2_0_1 : ∀ x ∈ Set.Icc (Mid false true false 0 - δ) (Mid false true false 0 + δ),
    0 < sg (Sig false true false 0 1) 1 * cofP false true false 1 x := by
  intro x hx
  have e : cofP false true false 1 x = cub (18:ℝ) (-10:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true false 0 = ((-3286551:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false true false 0 1) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_2_0_2 : ∀ x ∈ Set.Icc (Mid false true false 0 - δ) (Mid false true false 0 + δ),
    0 < sg (Sig false true false 0 2) 1 * cofP false true false 2 x := by
  intro x hx
  have e : cofP false true false 2 x = cub (30:ℝ) (6:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true false 0 = ((-3286551:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false true false 0 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_2_0_3 : ∀ x ∈ Set.Icc (Mid false true false 0 - δ) (Mid false true false 0 + δ),
    0 < sg (Sig false true false 0 3) 1 * cofP false true false 3 x := by
  intro x hx
  have e : cofP false true false 3 x = cub (-24:ℝ) (-12:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true false 0 = ((-3286551:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false true false 0 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_2_1_0 : ∀ x ∈ Set.Icc (Mid false true false 1 - δ) (Mid false true false 1 + δ),
    0 < sg (Sig false true false 1 0) 1 * cofP false true false 0 x := by
  intro x hx
  have e : cofP false true false 0 x = cub (-36:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid false true false 1 = ((-2015453:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false true false 1 0) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_2_1_1 : ∀ x ∈ Set.Icc (Mid false true false 1 - δ) (Mid false true false 1 + δ),
    0 < sg (Sig false true false 1 1) 1 * cofP false true false 1 x := by
  intro x hx
  have e : cofP false true false 1 x = cub (18:ℝ) (-10:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true false 1 = ((-2015453:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false true false 1 1) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_2_1_2 : ∀ x ∈ Set.Icc (Mid false true false 1 - δ) (Mid false true false 1 + δ),
    0 < sg (Sig false true false 1 2) 1 * cofP false true false 2 x := by
  intro x hx
  have e : cofP false true false 2 x = cub (30:ℝ) (6:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true false 1 = ((-2015453:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false true false 1 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_2_1_3 : ∀ x ∈ Set.Icc (Mid false true false 1 - δ) (Mid false true false 1 + δ),
    0 < sg (Sig false true false 1 3) 1 * cofP false true false 3 x := by
  intro x hx
  have e : cofP false true false 3 x = cub (-24:ℝ) (-12:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true false 1 = ((-2015453:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig false true false 1 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_2_2_0 : ∀ x ∈ Set.Icc (Mid false true false 2 - δ) (Mid false true false 2 + δ),
    0 < sg (Sig false true false 2 0) 1 * cofP false true false 0 x := by
  intro x hx
  have e : cofP false true false 0 x = cub (-36:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid false true false 2 = ((26389:ℝ)/65536) := by simp [Mid]
  have hs : sg (Sig false true false 2 0) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_2_2_1 : ∀ x ∈ Set.Icc (Mid false true false 2 - δ) (Mid false true false 2 + δ),
    0 < sg (Sig false true false 2 1) 1 * cofP false true false 1 x := by
  intro x hx
  have e : cofP false true false 1 x = cub (18:ℝ) (-10:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true false 2 = ((26389:ℝ)/65536) := by simp [Mid]
  have hs : sg (Sig false true false 2 1) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_2_2_2 : ∀ x ∈ Set.Icc (Mid false true false 2 - δ) (Mid false true false 2 + δ),
    0 < sg (Sig false true false 2 2) 1 * cofP false true false 2 x := by
  intro x hx
  have e : cofP false true false 2 x = cub (30:ℝ) (6:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true false 2 = ((26389:ℝ)/65536) := by simp [Mid]
  have hs : sg (Sig false true false 2 2) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_2_2_3 : ∀ x ∈ Set.Icc (Mid false true false 2 - δ) (Mid false true false 2 + δ),
    0 < sg (Sig false true false 2 3) 1 * cofP false true false 3 x := by
  intro x hx
  have e : cofP false true false 3 x = cub (-24:ℝ) (-12:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true false 2 = ((26389:ℝ)/65536) := by simp [Mid]
  have hs : sg (Sig false true false 2 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_2_3_0 : ∀ x ∈ Set.Icc (Mid false true false 3 - δ) (Mid false true false 3 + δ),
    0 < sg (Sig false true false 3 0) 1 * cofP false true false 0 x := by
  intro x hx
  have e : cofP false true false 0 x = cub (-36:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid false true false 3 = ((486291:ℝ)/131072) := by simp [Mid]
  have hs : sg (Sig false true false 3 0) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_2_3_1 : ∀ x ∈ Set.Icc (Mid false true false 3 - δ) (Mid false true false 3 + δ),
    0 < sg (Sig false true false 3 1) 1 * cofP false true false 1 x := by
  intro x hx
  have e : cofP false true false 1 x = cub (18:ℝ) (-10:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true false 3 = ((486291:ℝ)/131072) := by simp [Mid]
  have hs : sg (Sig false true false 3 1) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_2_3_2 : ∀ x ∈ Set.Icc (Mid false true false 3 - δ) (Mid false true false 3 + δ),
    0 < sg (Sig false true false 3 2) 1 * cofP false true false 2 x := by
  intro x hx
  have e : cofP false true false 2 x = cub (30:ℝ) (6:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true false 3 = ((486291:ℝ)/131072) := by simp [Mid]
  have hs : sg (Sig false true false 3 2) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_2_3_3 : ∀ x ∈ Set.Icc (Mid false true false 3 - δ) (Mid false true false 3 + δ),
    0 < sg (Sig false true false 3 3) 1 * cofP false true false 3 x := by
  intro x hx
  have e : cofP false true false 3 x = cub (-24:ℝ) (-12:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true false 3 = ((486291:ℝ)/131072) := by simp [Mid]
  have hs : sg (Sig false true false 3 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_3_0_0 : ∀ x ∈ Set.Icc (Mid false true true 0 - δ) (Mid false true true 0 + δ),
    0 < sg (Sig false true true 0 0) 1 * cofP false true true 0 x := by
  intro x hx
  have e : cofP false true true 0 x = cub (-24:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid false true true 0 = (-6:ℝ) := by simp [Mid]
  have hs : sg (Sig false true true 0 0) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_3_0_1 : ∀ x ∈ Set.Icc (Mid false true true 0 - δ) (Mid false true true 0 + δ),
    0 < sg (Sig false true true 0 1) 1 * cofP false true true 1 x := by
  intro x hx
  have e : cofP false true true 1 x = cub (24:ℝ) (-10:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true true 0 = (-6:ℝ) := by simp [Mid]
  have hs : sg (Sig false true true 0 1) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_3_0_2 : ∀ x ∈ Set.Icc (Mid false true true 0 - δ) (Mid false true true 0 + δ),
    0 < sg (Sig false true true 0 2) 1 * cofP false true true 2 x := by
  intro x hx
  have e : cofP false true true 2 x = cub (-24:ℝ) (-6:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true true 0 = (-6:ℝ) := by simp [Mid]
  have hs : sg (Sig false true true 0 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_3_0_3 : ∀ x ∈ Set.Icc (Mid false true true 0 - δ) (Mid false true true 0 + δ),
    0 < sg (Sig false true true 0 3) 1 * cofP false true true 3 x := by
  intro x hx
  have e : cofP false true true 3 x = cub (-24:ℝ) (-18:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true true 0 = (-6:ℝ) := by simp [Mid]
  have hs : sg (Sig false true true 0 3) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_3_1_0 : ∀ x ∈ Set.Icc (Mid false true true 1 - δ) (Mid false true true 1 + δ),
    0 < sg (Sig false true true 1 0) 1 * cofP false true true 0 x := by
  intro x hx
  have e : cofP false true true 0 x = cub (-24:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid false true true 1 = (-4:ℝ) := by simp [Mid]
  have hs : sg (Sig false true true 1 0) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_3_1_1 : ∀ x ∈ Set.Icc (Mid false true true 1 - δ) (Mid false true true 1 + δ),
    0 < sg (Sig false true true 1 1) 1 * cofP false true true 1 x := by
  intro x hx
  have e : cofP false true true 1 x = cub (24:ℝ) (-10:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true true 1 = (-4:ℝ) := by simp [Mid]
  have hs : sg (Sig false true true 1 1) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_3_1_2 : ∀ x ∈ Set.Icc (Mid false true true 1 - δ) (Mid false true true 1 + δ),
    0 < sg (Sig false true true 1 2) 1 * cofP false true true 2 x := by
  intro x hx
  have e : cofP false true true 2 x = cub (-24:ℝ) (-6:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true true 1 = (-4:ℝ) := by simp [Mid]
  have hs : sg (Sig false true true 1 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_3_1_3 : ∀ x ∈ Set.Icc (Mid false true true 1 - δ) (Mid false true true 1 + δ),
    0 < sg (Sig false true true 1 3) 1 * cofP false true true 3 x := by
  intro x hx
  have e : cofP false true true 3 x = cub (-24:ℝ) (-18:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true true 1 = (-4:ℝ) := by simp [Mid]
  have hs : sg (Sig false true true 1 3) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_3_2_0 : ∀ x ∈ Set.Icc (Mid false true true 2 - δ) (Mid false true true 2 + δ),
    0 < sg (Sig false true true 2 0) 1 * cofP false true true 0 x := by
  intro x hx
  have e : cofP false true true 0 x = cub (-24:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid false true true 2 = (0:ℝ) := by simp [Mid]
  have hs : sg (Sig false true true 2 0) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_3_2_1 : ∀ x ∈ Set.Icc (Mid false true true 2 - δ) (Mid false true true 2 + δ),
    0 < sg (Sig false true true 2 1) 1 * cofP false true true 1 x := by
  intro x hx
  have e : cofP false true true 1 x = cub (24:ℝ) (-10:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true true 2 = (0:ℝ) := by simp [Mid]
  have hs : sg (Sig false true true 2 1) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_3_2_2 : ∀ x ∈ Set.Icc (Mid false true true 2 - δ) (Mid false true true 2 + δ),
    0 < sg (Sig false true true 2 2) 1 * cofP false true true 2 x := by
  intro x hx
  have e : cofP false true true 2 x = cub (-24:ℝ) (-6:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true true 2 = (0:ℝ) := by simp [Mid]
  have hs : sg (Sig false true true 2 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_3_2_3 : ∀ x ∈ Set.Icc (Mid false true true 2 - δ) (Mid false true true 2 + δ),
    0 < sg (Sig false true true 2 3) 1 * cofP false true true 3 x := by
  intro x hx
  have e : cofP false true true 3 x = cub (-24:ℝ) (-18:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true true 2 = (0:ℝ) := by simp [Mid]
  have hs : sg (Sig false true true 2 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_3_3_0 : ∀ x ∈ Set.Icc (Mid false true true 3 - δ) (Mid false true true 3 + δ),
    0 < sg (Sig false true true 3 0) 1 * cofP false true true 0 x := by
  intro x hx
  have e : cofP false true true 0 x = cub (-24:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid false true true 3 = (4:ℝ) := by simp [Mid]
  have hs : sg (Sig false true true 3 0) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_3_3_1 : ∀ x ∈ Set.Icc (Mid false true true 3 - δ) (Mid false true true 3 + δ),
    0 < sg (Sig false true true 3 1) 1 * cofP false true true 1 x := by
  intro x hx
  have e : cofP false true true 1 x = cub (24:ℝ) (-10:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true true 3 = (4:ℝ) := by simp [Mid]
  have hs : sg (Sig false true true 3 1) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_3_3_2 : ∀ x ∈ Set.Icc (Mid false true true 3 - δ) (Mid false true true 3 + δ),
    0 < sg (Sig false true true 3 2) 1 * cofP false true true 2 x := by
  intro x hx
  have e : cofP false true true 2 x = cub (-24:ℝ) (-6:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true true 3 = (4:ℝ) := by simp [Mid]
  have hs : sg (Sig false true true 3 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_3_3_3 : ∀ x ∈ Set.Icc (Mid false true true 3 - δ) (Mid false true true 3 + δ),
    0 < sg (Sig false true true 3 3) 1 * cofP false true true 3 x := by
  intro x hx
  have e : cofP false true true 3 x = cub (-24:ℝ) (-18:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid false true true 3 = (4:ℝ) := by simp [Mid]
  have hs : sg (Sig false true true 3 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_4_0_0 : ∀ x ∈ Set.Icc (Mid true false false 0 - δ) (Mid true false false 0 + δ),
    0 < sg (Sig true false false 0 0) 1 * cofP true false false 0 x := by
  intro x hx
  have e : cofP true false false 0 x = cub (-36:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid true false false 0 = (-6:ℝ) := by simp [Mid]
  have hs : sg (Sig true false false 0 0) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_4_0_1 : ∀ x ∈ Set.Icc (Mid true false false 0 - δ) (Mid true false false 0 + δ),
    0 < sg (Sig true false false 0 1) 1 * cofP true false false 1 x := by
  intro x hx
  have e : cofP true false false 1 x = cub (36:ℝ) (-8:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false false 0 = (-6:ℝ) := by simp [Mid]
  have hs : sg (Sig true false false 0 1) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_4_0_2 : ∀ x ∈ Set.Icc (Mid true false false 0 - δ) (Mid true false false 0 + δ),
    0 < sg (Sig true false false 0 2) 1 * cofP true false false 2 x := by
  intro x hx
  have e : cofP true false false 2 x = cub (12:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false false 0 = (-6:ℝ) := by simp [Mid]
  have hs : sg (Sig true false false 0 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_4_0_3 : ∀ x ∈ Set.Icc (Mid true false false 0 - δ) (Mid true false false 0 + δ),
    0 < sg (Sig true false false 0 3) 1 * cofP true false false 3 x := by
  intro x hx
  have e : cofP true false false 3 x = cub (12:ℝ) (-6:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false false 0 = (-6:ℝ) := by simp [Mid]
  have hs : sg (Sig true false false 0 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_4_1_0 : ∀ x ∈ Set.Icc (Mid true false false 1 - δ) (Mid true false false 1 + δ),
    0 < sg (Sig true false false 1 0) 1 * cofP true false false 0 x := by
  intro x hx
  have e : cofP true false false 0 x = cub (-36:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid true false false 1 = ((-4829271:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true false false 1 0) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_4_1_1 : ∀ x ∈ Set.Icc (Mid true false false 1 - δ) (Mid true false false 1 + δ),
    0 < sg (Sig true false false 1 1) 1 * cofP true false false 1 x := by
  intro x hx
  have e : cofP true false false 1 x = cub (36:ℝ) (-8:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false false 1 = ((-4829271:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true false false 1 1) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_4_1_2 : ∀ x ∈ Set.Icc (Mid true false false 1 - δ) (Mid true false false 1 + δ),
    0 < sg (Sig true false false 1 2) 1 * cofP true false false 2 x := by
  intro x hx
  have e : cofP true false false 2 x = cub (12:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false false 1 = ((-4829271:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true false false 1 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_4_1_3 : ∀ x ∈ Set.Icc (Mid true false false 1 - δ) (Mid true false false 1 + δ),
    0 < sg (Sig true false false 1 3) 1 * cofP true false false 3 x := by
  intro x hx
  have e : cofP true false false 3 x = cub (12:ℝ) (-6:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false false 1 = ((-4829271:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true false false 1 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_4_2_0 : ∀ x ∈ Set.Icc (Mid true false false 2 - δ) (Mid true false false 2 + δ),
    0 < sg (Sig true false false 2 0) 1 * cofP true false false 0 x := by
  intro x hx
  have e : cofP true false false 0 x = cub (-36:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid true false false 2 = (2:ℝ) := by simp [Mid]
  have hs : sg (Sig true false false 2 0) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_4_2_1 : ∀ x ∈ Set.Icc (Mid true false false 2 - δ) (Mid true false false 2 + δ),
    0 < sg (Sig true false false 2 1) 1 * cofP true false false 1 x := by
  intro x hx
  have e : cofP true false false 1 x = cub (36:ℝ) (-8:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false false 2 = (2:ℝ) := by simp [Mid]
  have hs : sg (Sig true false false 2 1) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_4_2_2 : ∀ x ∈ Set.Icc (Mid true false false 2 - δ) (Mid true false false 2 + δ),
    0 < sg (Sig true false false 2 2) 1 * cofP true false false 2 x := by
  intro x hx
  have e : cofP true false false 2 x = cub (12:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false false 2 = (2:ℝ) := by simp [Mid]
  have hs : sg (Sig true false false 2 2) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_4_2_3 : ∀ x ∈ Set.Icc (Mid true false false 2 - δ) (Mid true false false 2 + δ),
    0 < sg (Sig true false false 2 3) 1 * cofP true false false 3 x := by
  intro x hx
  have e : cofP true false false 3 x = cub (12:ℝ) (-6:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false false 2 = (2:ℝ) := by simp [Mid]
  have hs : sg (Sig true false false 2 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_4_3_0 : ∀ x ∈ Set.Icc (Mid true false false 3 - δ) (Mid true false false 3 + δ),
    0 < sg (Sig true false false 3 0) 1 * cofP true false false 0 x := by
  intro x hx
  have e : cofP true false false 0 x = cub (-36:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid true false false 3 = ((2732119:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true false false 3 0) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_4_3_1 : ∀ x ∈ Set.Icc (Mid true false false 3 - δ) (Mid true false false 3 + δ),
    0 < sg (Sig true false false 3 1) 1 * cofP true false false 1 x := by
  intro x hx
  have e : cofP true false false 1 x = cub (36:ℝ) (-8:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false false 3 = ((2732119:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true false false 3 1) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_4_3_2 : ∀ x ∈ Set.Icc (Mid true false false 3 - δ) (Mid true false false 3 + δ),
    0 < sg (Sig true false false 3 2) 1 * cofP true false false 2 x := by
  intro x hx
  have e : cofP true false false 2 x = cub (12:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false false 3 = ((2732119:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true false false 3 2) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_4_3_3 : ∀ x ∈ Set.Icc (Mid true false false 3 - δ) (Mid true false false 3 + δ),
    0 < sg (Sig true false false 3 3) 1 * cofP true false false 3 x := by
  intro x hx
  have e : cofP true false false 3 x = cub (12:ℝ) (-6:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false false 3 = ((2732119:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true false false 3 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_5_0_0 : ∀ x ∈ Set.Icc (Mid true false true 0 - δ) (Mid true false true 0 + δ),
    0 < sg (Sig true false true 0 0) 1 * cofP true false true 0 x := by
  intro x hx
  have e : cofP true false true 0 x = cub (-24:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid true false true 0 = ((-3286551:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true false true 0 0) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_5_0_1 : ∀ x ∈ Set.Icc (Mid true false true 0 - δ) (Mid true false true 0 + δ),
    0 < sg (Sig true false true 0 1) 1 * cofP true false true 1 x := by
  intro x hx
  have e : cofP true false true 1 x = cub (30:ℝ) (-8:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false true 0 = ((-3286551:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true false true 0 1) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_5_0_2 : ∀ x ∈ Set.Icc (Mid true false true 0 - δ) (Mid true false true 0 + δ),
    0 < sg (Sig true false true 0 2) 1 * cofP true false true 2 x := by
  intro x hx
  have e : cofP true false true 2 x = cub (-6:ℝ) (-12:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false true 0 = ((-3286551:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true false true 0 2) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_5_0_3 : ∀ x ∈ Set.Icc (Mid true false true 0 - δ) (Mid true false true 0 + δ),
    0 < sg (Sig true false true 0 3) 1 * cofP true false true 3 x := by
  intro x hx
  have e : cofP true false true 3 x = cub (-24:ℝ) (-12:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false true 0 = ((-3286551:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true false true 0 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_5_1_0 : ∀ x ∈ Set.Icc (Mid true false true 1 - δ) (Mid true false true 1 + δ),
    0 < sg (Sig true false true 1 0) 1 * cofP true false true 0 x := by
  intro x hx
  have e : cofP true false true 0 x = cub (-24:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid true false true 1 = ((-2015453:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true false true 1 0) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_5_1_1 : ∀ x ∈ Set.Icc (Mid true false true 1 - δ) (Mid true false true 1 + δ),
    0 < sg (Sig true false true 1 1) 1 * cofP true false true 1 x := by
  intro x hx
  have e : cofP true false true 1 x = cub (30:ℝ) (-8:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false true 1 = ((-2015453:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true false true 1 1) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_5_1_2 : ∀ x ∈ Set.Icc (Mid true false true 1 - δ) (Mid true false true 1 + δ),
    0 < sg (Sig true false true 1 2) 1 * cofP true false true 2 x := by
  intro x hx
  have e : cofP true false true 2 x = cub (-6:ℝ) (-12:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false true 1 = ((-2015453:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true false true 1 2) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_5_1_3 : ∀ x ∈ Set.Icc (Mid true false true 1 - δ) (Mid true false true 1 + δ),
    0 < sg (Sig true false true 1 3) 1 * cofP true false true 3 x := by
  intro x hx
  have e : cofP true false true 3 x = cub (-24:ℝ) (-12:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false true 1 = ((-2015453:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true false true 1 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_5_2_0 : ∀ x ∈ Set.Icc (Mid true false true 2 - δ) (Mid true false true 2 + δ),
    0 < sg (Sig true false true 2 0) 1 * cofP true false true 0 x := by
  intro x hx
  have e : cofP true false true 0 x = cub (-24:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid true false true 2 = ((26389:ℝ)/65536) := by simp [Mid]
  have hs : sg (Sig true false true 2 0) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_5_2_1 : ∀ x ∈ Set.Icc (Mid true false true 2 - δ) (Mid true false true 2 + δ),
    0 < sg (Sig true false true 2 1) 1 * cofP true false true 1 x := by
  intro x hx
  have e : cofP true false true 1 x = cub (30:ℝ) (-8:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false true 2 = ((26389:ℝ)/65536) := by simp [Mid]
  have hs : sg (Sig true false true 2 1) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_5_2_2 : ∀ x ∈ Set.Icc (Mid true false true 2 - δ) (Mid true false true 2 + δ),
    0 < sg (Sig true false true 2 2) 1 * cofP true false true 2 x := by
  intro x hx
  have e : cofP true false true 2 x = cub (-6:ℝ) (-12:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false true 2 = ((26389:ℝ)/65536) := by simp [Mid]
  have hs : sg (Sig true false true 2 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_5_2_3 : ∀ x ∈ Set.Icc (Mid true false true 2 - δ) (Mid true false true 2 + δ),
    0 < sg (Sig true false true 2 3) 1 * cofP true false true 3 x := by
  intro x hx
  have e : cofP true false true 3 x = cub (-24:ℝ) (-12:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false true 2 = ((26389:ℝ)/65536) := by simp [Mid]
  have hs : sg (Sig true false true 2 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_5_3_0 : ∀ x ∈ Set.Icc (Mid true false true 3 - δ) (Mid true false true 3 + δ),
    0 < sg (Sig true false true 3 0) 1 * cofP true false true 0 x := by
  intro x hx
  have e : cofP true false true 0 x = cub (-24:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid true false true 3 = ((486291:ℝ)/131072) := by simp [Mid]
  have hs : sg (Sig true false true 3 0) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_5_3_1 : ∀ x ∈ Set.Icc (Mid true false true 3 - δ) (Mid true false true 3 + δ),
    0 < sg (Sig true false true 3 1) 1 * cofP true false true 1 x := by
  intro x hx
  have e : cofP true false true 1 x = cub (30:ℝ) (-8:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false true 3 = ((486291:ℝ)/131072) := by simp [Mid]
  have hs : sg (Sig true false true 3 1) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_5_3_2 : ∀ x ∈ Set.Icc (Mid true false true 3 - δ) (Mid true false true 3 + δ),
    0 < sg (Sig true false true 3 2) 1 * cofP true false true 2 x := by
  intro x hx
  have e : cofP true false true 2 x = cub (-6:ℝ) (-12:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false true 3 = ((486291:ℝ)/131072) := by simp [Mid]
  have hs : sg (Sig true false true 3 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_5_3_3 : ∀ x ∈ Set.Icc (Mid true false true 3 - δ) (Mid true false true 3 + δ),
    0 < sg (Sig true false true 3 3) 1 * cofP true false true 3 x := by
  intro x hx
  have e : cofP true false true 3 x = cub (-24:ℝ) (-12:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true false true 3 = ((486291:ℝ)/131072) := by simp [Mid]
  have hs : sg (Sig true false true 3 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_6_0_0 : ∀ x ∈ Set.Icc (Mid true true false 0 - δ) (Mid true true false 0 + δ),
    0 < sg (Sig true true false 0 0) 1 * cofP true true false 0 x := by
  intro x hx
  have e : cofP true true false 0 x = cub (-24:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid true true false 0 = ((-2954591:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true true false 0 0) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_6_0_1 : ∀ x ∈ Set.Icc (Mid true true false 0 - δ) (Mid true true false 0 + δ),
    0 < sg (Sig true true false 0 1) 1 * cofP true true false 1 x := by
  intro x hx
  have e : cofP true true false 1 x = cub (30:ℝ) (-12:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true false 0 = ((-2954591:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true true false 0 1) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_6_0_2 : ∀ x ∈ Set.Icc (Mid true true false 0 - δ) (Mid true true false 0 + δ),
    0 < sg (Sig true true false 0 2) 1 * cofP true true false 2 x := by
  intro x hx
  have e : cofP true true false 2 x = cub (26:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true false 0 = ((-2954591:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true true false 0 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_6_0_3 : ∀ x ∈ Set.Icc (Mid true true false 0 - δ) (Mid true true false 0 + δ),
    0 < sg (Sig true true false 0 3) 1 * cofP true true false 3 x := by
  intro x hx
  have e : cofP true true false 3 x = cub (-8:ℝ) (-12:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true false 0 = ((-2954591:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true true false 0 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_6_1_0 : ∀ x ∈ Set.Icc (Mid true true false 1 - δ) (Mid true true false 1 + δ),
    0 < sg (Sig true true false 1 0) 1 * cofP true true false 0 x := by
  intro x hx
  have e : cofP true true false 0 x = cub (-24:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid true true false 1 = ((-1270329:ℝ)/262144) := by simp [Mid]
  have hs : sg (Sig true true false 1 0) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_6_1_1 : ∀ x ∈ Set.Icc (Mid true true false 1 - δ) (Mid true true false 1 + δ),
    0 < sg (Sig true true false 1 1) 1 * cofP true true false 1 x := by
  intro x hx
  have e : cofP true true false 1 x = cub (30:ℝ) (-12:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true false 1 = ((-1270329:ℝ)/262144) := by simp [Mid]
  have hs : sg (Sig true true false 1 1) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_6_1_2 : ∀ x ∈ Set.Icc (Mid true true false 1 - δ) (Mid true true false 1 + δ),
    0 < sg (Sig true true false 1 2) 1 * cofP true true false 2 x := by
  intro x hx
  have e : cofP true true false 2 x = cub (26:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true false 1 = ((-1270329:ℝ)/262144) := by simp [Mid]
  have hs : sg (Sig true true false 1 2) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_6_1_3 : ∀ x ∈ Set.Icc (Mid true true false 1 - δ) (Mid true true false 1 + δ),
    0 < sg (Sig true true false 1 3) 1 * cofP true true false 3 x := by
  intro x hx
  have e : cofP true true false 3 x = cub (-8:ℝ) (-12:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true false 1 = ((-1270329:ℝ)/262144) := by simp [Mid]
  have hs : sg (Sig true true false 1 3) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_6_2_0 : ∀ x ∈ Set.Icc (Mid true true false 2 - δ) (Mid true true false 2 + δ),
    0 < sg (Sig true true false 2 0) 1 * cofP true true false 0 x := by
  intro x hx
  have e : cofP true true false 0 x = cub (-24:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid true true false 2 = ((1127211:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true true false 2 0) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_6_2_1 : ∀ x ∈ Set.Icc (Mid true true false 2 - δ) (Mid true true false 2 + δ),
    0 < sg (Sig true true false 2 1) 1 * cofP true true false 1 x := by
  intro x hx
  have e : cofP true true false 1 x = cub (30:ℝ) (-12:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true false 2 = ((1127211:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true true false 2 1) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_6_2_2 : ∀ x ∈ Set.Icc (Mid true true false 2 - δ) (Mid true true false 2 + δ),
    0 < sg (Sig true true false 2 2) 1 * cofP true true false 2 x := by
  intro x hx
  have e : cofP true true false 2 x = cub (26:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true false 2 = ((1127211:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true true false 2 2) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_6_2_3 : ∀ x ∈ Set.Icc (Mid true true false 2 - δ) (Mid true true false 2 + δ),
    0 < sg (Sig true true false 2 3) 1 * cofP true true false 3 x := by
  intro x hx
  have e : cofP true true false 3 x = cub (-8:ℝ) (-12:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true false 2 = ((1127211:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true true false 2 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_6_3_0 : ∀ x ∈ Set.Icc (Mid true true false 3 - δ) (Mid true true false 3 + δ),
    0 < sg (Sig true true false 3 0) 1 * cofP true true false 0 x := by
  intro x hx
  have e : cofP true true false 0 x = cub (-24:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid true true false 3 = ((3571831:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true true false 3 0) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_6_3_1 : ∀ x ∈ Set.Icc (Mid true true false 3 - δ) (Mid true true false 3 + δ),
    0 < sg (Sig true true false 3 1) 1 * cofP true true false 1 x := by
  intro x hx
  have e : cofP true true false 1 x = cub (30:ℝ) (-12:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true false 3 = ((3571831:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true true false 3 1) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_6_3_2 : ∀ x ∈ Set.Icc (Mid true true false 3 - δ) (Mid true true false 3 + δ),
    0 < sg (Sig true true false 3 2) 1 * cofP true true false 2 x := by
  intro x hx
  have e : cofP true true false 2 x = cub (26:ℝ) (0:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true false 3 = ((3571831:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true true false 3 2) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_6_3_3 : ∀ x ∈ Set.Icc (Mid true true false 3 - δ) (Mid true true false 3 + δ),
    0 < sg (Sig true true false 3 3) 1 * cofP true true false 3 x := by
  intro x hx
  have e : cofP true true false 3 x = cub (-8:ℝ) (-12:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true false 3 = ((3571831:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true true false 3 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_7_0_0 : ∀ x ∈ Set.Icc (Mid true true true 0 - δ) (Mid true true true 0 + δ),
    0 < sg (Sig true true true 0 0) 1 * cofP true true true 0 x := by
  intro x hx
  have e : cofP true true true 0 x = cub (-36:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid true true true 0 = ((-5490415:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true true true 0 0) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_7_0_1 : ∀ x ∈ Set.Icc (Mid true true true 0 - δ) (Mid true true true 0 + δ),
    0 < sg (Sig true true true 0 1) 1 * cofP true true true 1 x := by
  intro x hx
  have e : cofP true true true 1 x = cub (12:ℝ) (-12:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true true 0 = ((-5490415:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true true true 0 1) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_7_0_2 : ∀ x ∈ Set.Icc (Mid true true true 0 - δ) (Mid true true true 0 + δ),
    0 < sg (Sig true true true 0 2) 1 * cofP true true true 2 x := by
  intro x hx
  have e : cofP true true true 2 x = cub (-28:ℝ) (-12:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true true 0 = ((-5490415:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true true true 0 2) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_7_0_3 : ∀ x ∈ Set.Icc (Mid true true true 0 - δ) (Mid true true true 0 + δ),
    0 < sg (Sig true true true 0 3) 1 * cofP true true true 3 x := by
  intro x hx
  have e : cofP true true true 3 x = cub (-44:ℝ) (-18:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true true 0 = ((-5490415:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true true true 0 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_7_1_0 : ∀ x ∈ Set.Icc (Mid true true true 1 - δ) (Mid true true true 1 + δ),
    0 < sg (Sig true true true 1 0) 1 * cofP true true true 0 x := by
  intro x hx
  have e : cofP true true true 0 x = cub (-36:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid true true true 1 = ((-2344687:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true true true 1 0) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_7_1_1 : ∀ x ∈ Set.Icc (Mid true true true 1 - δ) (Mid true true true 1 + δ),
    0 < sg (Sig true true true 1 1) 1 * cofP true true true 1 x := by
  intro x hx
  have e : cofP true true true 1 x = cub (12:ℝ) (-12:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true true 1 = ((-2344687:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true true true 1 1) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_7_1_2 : ∀ x ∈ Set.Icc (Mid true true true 1 - δ) (Mid true true true 1 + δ),
    0 < sg (Sig true true true 1 2) 1 * cofP true true true 2 x := by
  intro x hx
  have e : cofP true true true 2 x = cub (-28:ℝ) (-12:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true true 1 = ((-2344687:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true true true 1 2) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_7_1_3 : ∀ x ∈ Set.Icc (Mid true true true 1 - δ) (Mid true true true 1 + δ),
    0 < sg (Sig true true true 1 3) 1 * cofP true true true 3 x := by
  intro x hx
  have e : cofP true true true 3 x = cub (-44:ℝ) (-18:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true true 1 = ((-2344687:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true true true 1 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_7_2_0 : ∀ x ∈ Set.Icc (Mid true true true 2 - δ) (Mid true true true 2 + δ),
    0 < sg (Sig true true true 2 0) 1 * cofP true true true 0 x := by
  intro x hx
  have e : cofP true true true 0 x = cub (-36:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid true true true 2 = ((-801041:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true true true 2 0) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_7_2_1 : ∀ x ∈ Set.Icc (Mid true true true 2 - δ) (Mid true true true 2 + δ),
    0 < sg (Sig true true true 2 1) 1 * cofP true true true 1 x := by
  intro x hx
  have e : cofP true true true 1 x = cub (12:ℝ) (-12:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true true 2 = ((-801041:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true true true 2 1) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_7_2_2 : ∀ x ∈ Set.Icc (Mid true true true 2 - δ) (Mid true true true 2 + δ),
    0 < sg (Sig true true true 2 2) 1 * cofP true true true 2 x := by
  intro x hx
  have e : cofP true true true 2 x = cub (-28:ℝ) (-12:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true true 2 = ((-801041:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true true true 2 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_7_2_3 : ∀ x ∈ Set.Icc (Mid true true true 2 - δ) (Mid true true true 2 + δ),
    0 < sg (Sig true true true 2 3) 1 * cofP true true true 3 x := by
  intro x hx
  have e : cofP true true true 3 x = cub (-44:ℝ) (-18:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true true 2 = ((-801041:ℝ)/1048576) := by simp [Mid]
  have hs : sg (Sig true true true 2 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_7_3_0 : ∀ x ∈ Set.Icc (Mid true true true 3 - δ) (Mid true true true 3 + δ),
    0 < sg (Sig true true true 3 0) 1 * cofP true true true 0 x := by
  intro x hx
  have e : cofP true true true 0 x = cub (-36:ℝ) (-2:ℝ) (6:ℝ) (1:ℝ) x := by simp [cofP]
  have hm : Mid true true true 3 = ((2344687:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true true true 3 0) 1 = (1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_7_3_1 : ∀ x ∈ Set.Icc (Mid true true true 3 - δ) (Mid true true true 3 + δ),
    0 < sg (Sig true true true 3 1) 1 * cofP true true true 1 x := by
  intro x hx
  have e : cofP true true true 1 x = cub (12:ℝ) (-12:ℝ) (-3:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true true 3 = ((2344687:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true true true 3 1) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_7_3_2 : ∀ x ∈ Set.Icc (Mid true true true 3 - δ) (Mid true true true 3 + δ),
    0 < sg (Sig true true true 3 2) 1 * cofP true true true 2 x := by
  intro x hx
  have e : cofP true true true 2 x = cub (-28:ℝ) (-12:ℝ) (-1:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true true 3 = ((2344687:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true true true 3 2) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2_7_3_3 : ∀ x ∈ Set.Icc (Mid true true true 3 - δ) (Mid true true true 3 + δ),
    0 < sg (Sig true true true 3 3) 1 * cofP true true true 3 x := by
  intro x hx
  have e : cofP true true true 3 x = cub (-44:ℝ) (-18:ℝ) (-2:ℝ) (0:ℝ) x := by simp [cofP]
  have hm : Mid true true true 3 = ((2344687:ℝ)/524288) := by simp [Mid]
  have hs : sg (Sig true true true 3 3) 1 = (-1:ℝ) := by simp [Sig, sg]
  rw [e, hs]
  rw [hm] at hx
  exact cub_bound _ _ _ _ _ δ _ x (by norm_num) (by norm_num [δ]) hx
    (by norm_num [cub, δ, abs_of_nonneg, abs_of_nonpos])

theorem F2b_0 (k a : Fin 4) : ∀ x ∈ Set.Icc (Mid false false false k - δ) (Mid false false false k + δ),
    0 < sg (Sig false false false k a) 1 * cofP false false false a x := by
  fin_cases k <;> fin_cases a <;> first | exact F2_0_0_0 | exact F2_0_0_1 | exact F2_0_0_2 | exact F2_0_0_3 | exact F2_0_1_0 | exact F2_0_1_1 | exact F2_0_1_2 | exact F2_0_1_3 | exact F2_0_2_0 | exact F2_0_2_1 | exact F2_0_2_2 | exact F2_0_2_3 | exact F2_0_3_0 | exact F2_0_3_1 | exact F2_0_3_2 | exact F2_0_3_3

theorem F2b_1 (k a : Fin 4) : ∀ x ∈ Set.Icc (Mid false false true k - δ) (Mid false false true k + δ),
    0 < sg (Sig false false true k a) 1 * cofP false false true a x := by
  fin_cases k <;> fin_cases a <;> first | exact F2_1_0_0 | exact F2_1_0_1 | exact F2_1_0_2 | exact F2_1_0_3 | exact F2_1_1_0 | exact F2_1_1_1 | exact F2_1_1_2 | exact F2_1_1_3 | exact F2_1_2_0 | exact F2_1_2_1 | exact F2_1_2_2 | exact F2_1_2_3 | exact F2_1_3_0 | exact F2_1_3_1 | exact F2_1_3_2 | exact F2_1_3_3

theorem F2b_2 (k a : Fin 4) : ∀ x ∈ Set.Icc (Mid false true false k - δ) (Mid false true false k + δ),
    0 < sg (Sig false true false k a) 1 * cofP false true false a x := by
  fin_cases k <;> fin_cases a <;> first | exact F2_2_0_0 | exact F2_2_0_1 | exact F2_2_0_2 | exact F2_2_0_3 | exact F2_2_1_0 | exact F2_2_1_1 | exact F2_2_1_2 | exact F2_2_1_3 | exact F2_2_2_0 | exact F2_2_2_1 | exact F2_2_2_2 | exact F2_2_2_3 | exact F2_2_3_0 | exact F2_2_3_1 | exact F2_2_3_2 | exact F2_2_3_3

theorem F2b_3 (k a : Fin 4) : ∀ x ∈ Set.Icc (Mid false true true k - δ) (Mid false true true k + δ),
    0 < sg (Sig false true true k a) 1 * cofP false true true a x := by
  fin_cases k <;> fin_cases a <;> first | exact F2_3_0_0 | exact F2_3_0_1 | exact F2_3_0_2 | exact F2_3_0_3 | exact F2_3_1_0 | exact F2_3_1_1 | exact F2_3_1_2 | exact F2_3_1_3 | exact F2_3_2_0 | exact F2_3_2_1 | exact F2_3_2_2 | exact F2_3_2_3 | exact F2_3_3_0 | exact F2_3_3_1 | exact F2_3_3_2 | exact F2_3_3_3

theorem F2b_4 (k a : Fin 4) : ∀ x ∈ Set.Icc (Mid true false false k - δ) (Mid true false false k + δ),
    0 < sg (Sig true false false k a) 1 * cofP true false false a x := by
  fin_cases k <;> fin_cases a <;> first | exact F2_4_0_0 | exact F2_4_0_1 | exact F2_4_0_2 | exact F2_4_0_3 | exact F2_4_1_0 | exact F2_4_1_1 | exact F2_4_1_2 | exact F2_4_1_3 | exact F2_4_2_0 | exact F2_4_2_1 | exact F2_4_2_2 | exact F2_4_2_3 | exact F2_4_3_0 | exact F2_4_3_1 | exact F2_4_3_2 | exact F2_4_3_3

theorem F2b_5 (k a : Fin 4) : ∀ x ∈ Set.Icc (Mid true false true k - δ) (Mid true false true k + δ),
    0 < sg (Sig true false true k a) 1 * cofP true false true a x := by
  fin_cases k <;> fin_cases a <;> first | exact F2_5_0_0 | exact F2_5_0_1 | exact F2_5_0_2 | exact F2_5_0_3 | exact F2_5_1_0 | exact F2_5_1_1 | exact F2_5_1_2 | exact F2_5_1_3 | exact F2_5_2_0 | exact F2_5_2_1 | exact F2_5_2_2 | exact F2_5_2_3 | exact F2_5_3_0 | exact F2_5_3_1 | exact F2_5_3_2 | exact F2_5_3_3

theorem F2b_6 (k a : Fin 4) : ∀ x ∈ Set.Icc (Mid true true false k - δ) (Mid true true false k + δ),
    0 < sg (Sig true true false k a) 1 * cofP true true false a x := by
  fin_cases k <;> fin_cases a <;> first | exact F2_6_0_0 | exact F2_6_0_1 | exact F2_6_0_2 | exact F2_6_0_3 | exact F2_6_1_0 | exact F2_6_1_1 | exact F2_6_1_2 | exact F2_6_1_3 | exact F2_6_2_0 | exact F2_6_2_1 | exact F2_6_2_2 | exact F2_6_2_3 | exact F2_6_3_0 | exact F2_6_3_1 | exact F2_6_3_2 | exact F2_6_3_3

theorem F2b_7 (k a : Fin 4) : ∀ x ∈ Set.Icc (Mid true true true k - δ) (Mid true true true k + δ),
    0 < sg (Sig true true true k a) 1 * cofP true true true a x := by
  fin_cases k <;> fin_cases a <;> first | exact F2_7_0_0 | exact F2_7_0_1 | exact F2_7_0_2 | exact F2_7_0_3 | exact F2_7_1_0 | exact F2_7_1_1 | exact F2_7_1_2 | exact F2_7_1_3 | exact F2_7_2_0 | exact F2_7_2_1 | exact F2_7_2_2 | exact F2_7_2_3 | exact F2_7_3_0 | exact F2_7_3_1 | exact F2_7_3_2 | exact F2_7_3_3

theorem F2 (b0 b1 b2 : Bool) (k a : Fin 4) :
    ∀ x ∈ Set.Icc (Mid b0 b1 b2 k - δ) (Mid b0 b1 b2 k + δ),
      0 < sg (Sig b0 b1 b2 k a) 1 * cofP b0 b1 b2 a x := by
  cases b0 <;> cases b1 <;> cases b2
  · exact F2b_0 k a
  · exact F2b_1 k a
  · exact F2b_2 k a
  · exact F2b_3 k a
  · exact F2b_4 k a
  · exact F2b_5 k a
  · exact F2b_6 k a
  · exact F2b_7 k a

def rs (b0 b1 b2 : Bool) : Signing E := sigEquiv (false, false, false, b0, b1, b2)

theorem rs01 (b0 b1 b2 : Bool) : rs b0 b1 b2 e01 = false := sE01 _
theorem rs02 (b0 b1 b2 : Bool) : rs b0 b1 b2 e02 = false := sE02 _
theorem rs03 (b0 b1 b2 : Bool) : rs b0 b1 b2 e03 = false := sE03 _
theorem rs12 (b0 b1 b2 : Bool) : rs b0 b1 b2 e12 = b0 := sE12 _
theorem rs13 (b0 b1 b2 : Bool) : rs b0 b1 b2 e13 = b1 := sE13 _
theorem rs23 (b0 b1 b2 : Bool) : rs b0 b1 b2 e23 = b2 := sE23 _

theorem red01 (s : Signing E) : red s e01 = false := by simp [red, tt, e01]
theorem red02 (s : Signing E) : red s e02 = false := by simp [red, tt, e01, e02]
theorem red03 (s : Signing E) : red s e03 = false := by simp [red, tt, e01, e02, e03]
theorem red12 (s : Signing E) : red s e12 = (s e12 ^^ s e01 ^^ s e02) := by
  simp [red, tt, e01, e02, e12]
theorem red13 (s : Signing E) : red s e13 = (s e13 ^^ s e01 ^^ s e03) := by
  simp [red, tt, e01, e03, e13]
theorem red23 (s : Signing E) : red s e23 = (s e23 ^^ s e02 ^^ s e03) := by
  simp [red, tt, e02, e03, e23]

theorem red_eq (s : Signing E) : red s = rs (red s e12) (red s e13) (red s e23) := by
  funext e
  rcases E_cases e with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [rs01, red01]
  · rw [rs02, red02]
  · rw [rs03, red03]
  · rw [rs12]
  · rw [rs13]
  · rw [rs23]

theorem E_lt : ∀ p ∈ E, p.1 < p.2 := by decide

theorem entry_edge (h : Params E ℝ) (s : Signing E) (e : E) :
    entry h s e.1.1 e.1.2 = sg (s e) (h.2 e) := by
  obtain ⟨⟨i, j⟩, he⟩ := e
  rw [entry_lt (E_lt _ he) he]; rfl

theorem sign_iff (σ1 σ2 c : Bool) (v1 v2 w : ℝ) (hw : w < 0) (h1 : 0 < sg σ1 1 * v1)
    (h2 : 0 < sg σ2 1 * v2) : 0 < v1 * sg c w * v2 ↔ (σ1 ^^ σ2 ^^ c) = true := by
  have key : v1 * sg c w * v2 = (sg σ1 1 * v1) * (sg σ2 1 * v2) * (sg (σ1 ^^ σ2 ^^ c) 1 * w) := by
    cases σ1 <;> cases σ2 <;> cases c <;> simp [sg] <;> ring
  have hP := mul_pos h1 h2
  have s0 : sg false 1 = 1 := by simp [sg]
  have s1 : sg true 1 = -1 := by simp [sg]
  rw [key]
  cases hx : (σ1 ^^ σ2 ^^ c)
  · rw [s0, one_mul]
    constructor
    · intro hc; nlinarith [mul_neg_of_pos_of_neg hP hw]
    · intro hc; exact absurd hc (by decide)
  · rw [s1]
    simp only [iff_true]
    nlinarith [mul_pos hP (neg_pos.2 hw)]

theorem surplus_rs (h : Params E ℝ) (hneg : ∀ e, h.2 e < 0) (b0 b1 b2 : Bool) (k : Fin 4) (x : ℝ)
    (hv : ∀ a, 0 < sg (Sig b0 b1 b2 k a) 1 * cofF (characteristic h (rs b0 b1 b2) x) a) :
    surplus h (rs b0 b1 b2) k x = Tv b0 b1 b2 k.val := by
  unfold surplus
  simp only [cof_eq]
  rw [Finset.filter_congr (q := fun e : E =>
      (Sig b0 b1 b2 k e.1.1 ^^ Sig b0 b1 b2 k e.1.2 ^^ rs b0 b1 b2 e) = true)
    (fun e _ => by rw [entry_edge]; exact sign_iff _ _ _ _ _ _ (hneg e) (hv _) (hv _))]
  cases b0 <;> cases b1 <;> cases b2 <;> fin_cases k <;> decide

theorem cont_det (r : Signing E) (x : ℝ) :
    Continuous fun h : Params E ℝ => (characteristic h r x).det :=
  ((cont_char r).comp (continuous_id.prodMk continuous_const)).matrix_det

theorem ev_det (b0 b1 b2 : Bool) (k : Fin 4) : ∀ᶠ h in 𝓝 hs,
    0 < Tau b0 b1 b2 k * (characteristic h (rs b0 b1 b2) (Mid b0 b1 b2 k - δ)).det ∧
    Tau b0 b1 b2 k * (characteristic h (rs b0 b1 b2) (Mid b0 b1 b2 k + δ)).det < 0 := by
  have p1 := (polys (rs b0 b1 b2) (rs01 _ _ _) (rs02 _ _ _) (rs03 _ _ _) (Mid b0 b1 b2 k - δ)).1
  have p2 := (polys (rs b0 b1 b2) (rs01 _ _ _) (rs02 _ _ _) (rs03 _ _ _) (Mid b0 b1 b2 k + δ)).1
  rw [rs12, rs13, rs23] at p1 p2
  obtain ⟨f1, f2⟩ := F1 b0 b1 b2 k
  have q1 : 0 < Tau b0 b1 b2 k * (characteristic hs (rs b0 b1 b2) (Mid b0 b1 b2 k - δ)).det := by
    rw [p1]; exact f1
  have q2 : Tau b0 b1 b2 k * (characteristic hs (rs b0 b1 b2) (Mid b0 b1 b2 k + δ)).det < 0 := by
    rw [p2]; exact f2
  exact (((continuous_const.mul (cont_det (rs b0 b1 b2) _)).continuousAt).eventually
    (lt_mem_nhds q1)).and
    (((continuous_const.mul (cont_det (rs b0 b1 b2) _)).continuousAt).eventually (gt_mem_nhds q2))

theorem ev_cof (b0 b1 b2 : Bool) (k a : Fin 4) : ∀ᶠ h in 𝓝 hs,
    ∀ x ∈ Set.Icc (Mid b0 b1 b2 k - δ) (Mid b0 b1 b2 k + δ),
      0 < sg (Sig b0 b1 b2 k a) 1 * cofF (characteristic h (rs b0 b1 b2) x) a := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro y hy
  have hc : Continuous fun z : Params E ℝ × ℝ =>
      sg (Sig b0 b1 b2 k a) 1 * cofF (characteristic z.1 (rs b0 b1 b2) z.2) a :=
    continuous_const.mul (cont_cofF _ (cont_char _) a)
  have hpos : 0 < sg (Sig b0 b1 b2 k a) 1 * cofF (characteristic hs (rs b0 b1 b2) y) a := by
    rw [(polys _ (rs01 _ _ _) (rs02 _ _ _) (rs03 _ _ _) y).2, rs12, rs13, rs23]
    exact F2 _ _ _ _ _ y hy
  exact hc.continuousAt.eventually (lt_mem_nhds hpos)

def Good' (h : Params E ℝ) : Prop := ∀ b0 b1 b2 : Bool, ∀ k : Fin 4,
    (0 < Tau b0 b1 b2 k * (characteristic h (rs b0 b1 b2) (Mid b0 b1 b2 k - δ)).det ∧
    Tau b0 b1 b2 k * (characteristic h (rs b0 b1 b2) (Mid b0 b1 b2 k + δ)).det < 0) ∧
    ∀ a : Fin 4, ∀ x ∈ Set.Icc (Mid b0 b1 b2 k - δ) (Mid b0 b1 b2 k + δ),
      0 < sg (Sig b0 b1 b2 k a) 1 * cofF (characteristic h (rs b0 b1 b2) x) a

theorem evAll : ∀ᶠ h in 𝓝 hs, Good' h :=
  Filter.eventually_all.2 fun b0 => Filter.eventually_all.2 fun b1 =>
    Filter.eventually_all.2 fun b2 => Filter.eventually_all.2 fun k =>
      (ev_det b0 b1 b2 k).and (Filter.eventually_all.2 fun a => ev_cof b0 b1 b2 k a)

theorem key (h : Params E ℝ) (hneg : ∀ e, h.2 e < 0) (hP : Good' h)
    (roots : Signing E → Fin 4 → ℝ) (hS : Spectrum h roots) (p : Signing E × Fin 4) :
    surplus h p.1 p.2 (roots p.1 p.2) = TT p := by
  obtain ⟨s, k⟩ := p
  obtain ⟨b0, hb0⟩ : ∃ b, red s e12 = b := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ b, red s e13 = b := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ b, red s e23 = b := ⟨_, rfl⟩
  have hr : red s = rs b0 b1 b2 := by rw [red_eq s, hb0, hb1, hb2]
  have hloc : ∀ j, roots s j ∈ Set.Icc (Mid b0 b1 b2 j - δ) (Mid b0 b1 b2 j + δ) := by
    apply root_loc (signedMatrix h (rs b0 b1 b2)) (roots s) (hS s).1
    · intro j
      have := ((hS s).2 j).1
      rw [det_char_gauge, hr] at this
      exact this
    · intro j; unfold δ; linarith
    · intro j; have := F3 b0 b1 b2 j; unfold δ; linarith
    · intro j
      obtain ⟨⟨d1, d2⟩, -⟩ := hP b0 b1 b2 j
      have hT : Tau b0 b1 b2 j * Tau b0 b1 b2 j = 1 := by
        rw [Tau_eq]; fin_cases j <;> simp
      have e1 : (Matrix.scalar (Fin 4) (Mid b0 b1 b2 j - δ) - signedMatrix h (rs b0 b1 b2)).det *
          (Matrix.scalar (Fin 4) (Mid b0 b1 b2 j + δ) - signedMatrix h (rs b0 b1 b2)).det =
          (Tau b0 b1 b2 j * (characteristic h (rs b0 b1 b2) (Mid b0 b1 b2 j - δ)).det) *
          (Tau b0 b1 b2 j * (characteristic h (rs b0 b1 b2) (Mid b0 b1 b2 j + δ)).det) := by
        rw [show Tau b0 b1 b2 j * (characteristic h (rs b0 b1 b2) (Mid b0 b1 b2 j - δ)).det *
          (Tau b0 b1 b2 j * (characteristic h (rs b0 b1 b2) (Mid b0 b1 b2 j + δ)).det) =
          (Tau b0 b1 b2 j * Tau b0 b1 b2 j) * ((characteristic h (rs b0 b1 b2) (Mid b0 b1 b2 j - δ)).det *
          (characteristic h (rs b0 b1 b2) (Mid b0 b1 b2 j + δ)).det) by ring, hT, one_mul]
        rfl
      rw [e1]
      exact mul_neg_of_pos_of_neg d1 d2
  show surplus h s k (roots s k) = TT (s, k)
  rw [surplus_gauge, hr, surplus_rs h hneg _ _ _ k _ (fun a => (hP b0 b1 b2 k).2 a _ (hloc k))]
  simp only [TT]
  rw [← red12, ← red13, ← red23, hb0, hb1, hb2]

theorem conn : (graph E).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w => ?_⟩
  by_cases hw : w = 0
  · subst hw; rfl
  · apply SimpleGraph.Adj.reachable
    have hE : ∀ w : Fin 4, w ≠ 0 → (0, w) ∈ E := by decide
    exact ⟨Ne.symm hw, Or.inl (hE w hw)⟩

theorem hs_dom : hs ∈ domain E := by
  intro e
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hsv
  rcases E_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [w1, w2, w3, w4, w5, w6] <;> norm_num

theorem betti_E : betti E = 3 := by decide

end

end OMA.Dis

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2212_00830.main) := by
  intro H
  obtain ⟨Good, h1, -, -⟩ := H
  obtain ⟨hsub, -, hcl, -, hspec⟩ := h1 3 OMA.Dis.E OMA.Dis.E_lt OMA.Dis.conn
  have hfreq := mem_closure_iff_frequently.1 (hcl OMA.Dis.hs_dom)
  obtain ⟨h, hG, hP⟩ := (hfreq.and_eventually OMA.Dis.evAll).exists
  obtain ⟨roots, hS, hsym⟩ := hspec h hG
  have hneg : ∀ e, h.2 e < 0 := hsub hG
  have hc : ∀ j : ℤ, OMA.S_arxiv_2212_00830.counts h roots j =
      (Finset.univ.filter fun p => OMA.Dis.TT p = j).card := by
    intro j
    unfold OMA.S_arxiv_2212_00830.counts
    exact congrArg Finset.card
      (Finset.filter_congr (fun p _ => by rw [OMA.Dis.key h hneg hP roots hS p]))
  have hb : ((OMA.S_arxiv_2212_00830.betti OMA.Dis.E : ℕ) : ℤ) - 1 = 2 := by
    rw [OMA.Dis.betti_E]; norm_num
  have h3 : OMA.S_arxiv_2212_00830.counts h roots 1 = OMA.S_arxiv_2212_00830.counts h roots 2 :=
    (hsym 1).trans (congrArg _ hb)
  have h4 : (120 : ℕ) = 88 :=
    (OMA.Dis.cnt1.symm.trans ((hc 1).symm.trans (h3.trans (hc 2)))).trans OMA.Dis.cnt2
  exact absurd h4 (by decide)
