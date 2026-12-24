import OMAStatements.S_mo_256366
open OMA.S_mo_256366 hiding main
open Matrix

namespace M256366
private lemma memI {p β : ℝ} {a : ℤ} : Inputs p β a ↔ ⌊β*p⌋+1 ≤ a ∧ a ≤ ⌈p⌉-1 := by
  unfold Inputs
  rw [← Int.floor_lt, ← Int.lt_ceil]
  omega

private lemma positiveB {p β : ℝ} (hp : 0 < p) (hb : 0 < β) (hin : ∃ a, Inputs p β a) : 1 ≤ ⌊Real.sqrt p⌋ := by
  obtain ⟨a,ha,ha'⟩ := hin
  have hapos : (0:ℝ) < a := lt_trans (mul_pos hb hp) ha
  have hapos' : (1:ℤ) ≤ a := by exact_mod_cast (show (0:ℤ) < a by exact_mod_cast hapos)
  have hp' : (1:ℝ) ≤ p := le_trans (by exact_mod_cast hapos') ha'.le
  apply Int.le_floor.mpr
  simpa using Real.sqrt_le_sqrt hp'

private lemma slope {n : ℕ} (A : Mat n) (hd : A.det ≠ 0) (i : Fin n) : ∃ j, A.adjugate j i ≠ 0 := by
  by_contra! h
  have h' := congrFun (congrFun A.mul_adjugate i) i
  simp [Matrix.mul_apply,h] at h'
  exact hd (by simpa using h'.symm)

private lemma width {n : ℕ} {p β : ℝ} {u v : ℤ} (hf : Full n p β) (hu : Inputs p β u) (hv : Inputs p β v) : v-u ≤ 2*⌊Real.sqrt p⌋ := by
  classical
  obtain ⟨A,i,b,hd,h⟩ := hf
  obtain ⟨j,hj⟩ := slope A hd i
  let D := fun a : ℤ => A.cramer (Function.update b i a) j
  have hu' : |D u| ≤ ⌊Real.sqrt p⌋ := by simpa [D, Matrix.cramer_apply] using (h u hu).2 j
  have hv' : |D v| ≤ ⌊Real.sqrt p⌋ := by simpa [D, Matrix.cramer_apply] using (h v hv).2 j
  have delta : D v - D u = A.adjugate j i * (v-u) := by
    simp only [D, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [mul_sub]
    · intro k _ hk
      simp [Function.update_of_ne hk]
    · simp
  have hsum := abs_sub (D v) (D u)
  have hmag : 1 ≤ |A.adjugate j i| := by have := abs_pos.mpr hj; omega
  rw [delta, abs_mul] at hsum
  have hz := mul_le_mul_of_nonneg_right hmag (abs_nonneg (v-u))
  have hz' := le_abs_self (v-u)
  linarith

private lemma make1 {p β : ℝ} (hp : 0<p) (hb : 0<β) (small : ∀ a, Inputs p β a → a ≤ ⌊Real.sqrt p⌋) : Full 1 p β ∧ AllOrders 1 p β := by
  classical
  have hboth (a : ℤ) (ha : Inputs p β a) : 1 ≤ ⌊Real.sqrt p⌋ ∧ |a| ≤ ⌊Real.sqrt p⌋ := by
    have hh := lt_trans (mul_pos hb hp) ha.1
    have hh' : 0 < a := by exact_mod_cast hh
    exact ⟨positiveB hp hb ⟨a,ha⟩, by simpa [abs_of_pos hh'] using small a ha⟩
  constructor
  · refine ⟨1,0,0,by simp,?_⟩
    intro a ha
    obtain ⟨h1,h2⟩ := hboth a ha
    constructor
    · simpa using h1
    · intro j
      fin_cases j
      simpa [Matrix.det_fin_one] using h2
  · refine ⟨1,0,0,by simp,?_⟩
    intro a ha k hk r c
    obtain ⟨h1,h2⟩ := hboth a ha
    have hk' := Fintype.card_le_of_injective r r.injective
    simp at hk'
    have ek : k=1 := by omega
    subst k
    have er : r 0 = 0 := Subsingleton.elim _ _
    rw [Matrix.det_fin_one]
    change |(c 0).elim ((Function.update (0:Fin 1→ℤ) 0 a) (r 0)) ((1:Mat 1) (r 0))| ≤ _
    rw [er]
    cases hval : c 0 with
    | none => simpa using h2
    | some j => have ej : j=0 := Subsingleton.elim _ _; simpa [ej] using h1

private lemma full_single {p β : ℝ} (hf : Full 1 p β) {a : ℤ} (ha : Inputs p β a) : a ≤ ⌊Real.sqrt p⌋ := by
  obtain ⟨A,i,b,_,h⟩ := hf
  have hi : i=0 := Subsingleton.elim _ _
  have hj := (h a ha).2 0
  simpa [Matrix.det_fin_one,hi] using (le_trans (le_abs_self a) (show |a| ≤ ⌊Real.sqrt p⌋ by simpa [Matrix.det_fin_one,hi] using hj))

private lemma all_single {n : ℕ} {p β : ℝ} (hf : AllOrders n p β) {a : ℤ} (ha : Inputs p β a) : a ≤ ⌊Real.sqrt p⌋ := by
  classical
  obtain ⟨A,i,b,_,h⟩ := hf
  let r : Fin 1 ↪ Fin n := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  let c : Fin 1 ↪ Option (Fin n) := ⟨fun _ => none, fun _ _ _ => Subsingleton.elim _ _⟩
  have h' := h a ha 1 (by decide) r c
  rw [Matrix.det_fin_one] at h'
  change |Function.update b i a i| ≤ ⌊Real.sqrt p⌋ at h'
  exact le_trans (le_abs_self a) (by simpa using h')

private lemma make2 {p β : ℝ} (hp : 0<p) (hb : 0<β) (hex : ∃ a, Inputs p β a) (hw : (⌈p⌉-1) - (⌊β*p⌋+1) ≤ 2*⌊Real.sqrt p⌋) : Full 2 p β := by
  classical
  let K : ℤ := ⌈p⌉ - 1 - ⌊Real.sqrt p⌋
  let A : Mat 2 := !![1,K;0,1]
  refine ⟨A,0,![0,1],by simp [A, Matrix.det_fin_two],?_⟩
  intro a ha
  have h1 := positiveB hp hb hex
  obtain ⟨hl,hh⟩ := memI.mp ha
  have hK : |a-K| ≤ ⌊Real.sqrt p⌋ := by rw [abs_le]; dsimp [K]; constructor <;> omega
  constructor
  · simpa [A,Matrix.det_fin_two] using h1
  · intro j
    fin_cases j <;> simp [A, Matrix.det_fin_two, Function.update, hK, h1]

end M256366

 theorem OMA.solution : type_of% @OMA.S_mo_256366.main := by
  intro p β hp hb hb'
  dsimp only
  let l : ℤ := ⌊β*p⌋+1
  let h : ℤ := ⌈p⌉-1
  let B : ℤ := ⌊Real.sqrt p⌋
  change ((∃ n, AllOrders n p β) ↔ h<l ∨ h≤B) ∧ ((h<l ∨ h≤B) → AllOrders 1 p β) ∧ (Full 1 p β ↔ h<l ∨ h≤B) ∧ (¬(h<l ∨ h≤B) → ((∃ n, Full n p β) ↔ h-l≤2*B)) ∧ (¬(h<l ∨ h≤B) → h-l≤2*B → Full 2 p β)
  have hsmall : (h<l ∨ h≤B) ↔ ∀ a, Inputs p β a → a≤B := by
    constructor
    · intro hx a ha; obtain ⟨ha₁,ha₂⟩ := M256366.memI.mp ha; change l≤a at ha₁; change a≤h at ha₂; omega
    · intro hx; by_cases hlt : h<l
      · exact Or.inl hlt
      · exact Or.inr (hx h (M256366.memI.mpr ⟨by change l ≤ h; omega,le_rfl⟩))
  have one (hx : h<l ∨ h≤B) := M256366.make1 hp hb (hsmall.mp hx)
  have ends (hx : ¬(h<l ∨ h≤B)) : Inputs p β l ∧ Inputs p β h := by
    have hle : l ≤ h := by omega
    exact ⟨M256366.memI.mpr ⟨le_rfl, hle⟩,M256366.memI.mpr ⟨hle, le_rfl⟩⟩
  have two (hx : ¬(h<l ∨ h≤B)) (hw : h-l ≤ 2*B) := M256366.make2 hp hb ⟨l,(ends hx).1⟩ hw
  refine ⟨⟨?_,fun hs => ⟨1,(one hs).2⟩⟩,fun hs => (one hs).2,⟨?_,fun hs => (one hs).1⟩,?_,two⟩
  · rintro ⟨n,hn⟩; exact hsmall.mpr (fun _ ha => M256366.all_single hn ha)
  · intro hf; exact hsmall.mpr (fun _ ha => M256366.full_single hf ha)
  · intro hx; constructor
    · rintro ⟨n,hf⟩; exact M256366.width hf (ends hx).1 (ends hx).2
    · exact fun hw => ⟨2,two hx hw⟩
