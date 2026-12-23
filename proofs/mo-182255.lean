import OMAStatements.S_mo_182255

open OMA.S_mo_182255
open FlatGluing

namespace OMA.P_mo_182255

def stdFace : Face where
  u := (1, 0)
  v := (0, 1)
  oriented := by norm_num

def swapMate (e : Edge 2) : Edge 2 :=
  (⟨1 - e.1.val, by omega⟩, e.2)

def S : Pattern where
  n := 2
  positive := by norm_num
  face := fun _ => stdFace
  mate := swapMate
  twice := by
    intro ⟨⟨i, hi⟩, e⟩
    ext
    · dsimp [swapMate]; omega
    · rfl
  different := by
    intro ⟨⟨i, hi⟩, e⟩ h
    have hi' : 1 - i = i := by
      have := congrArg (fun x => x.1.val) h
      simpa [swapMate] using this
    omega
  compatible := by
    intro ⟨i, e⟩
    fin_cases e
    · refine ⟨(1, 0), -1, Or.inr rfl, ?_⟩
      intro t
      ext <;> simp [stdFace, Face.pos, side, rev, swapMate] <;> ring
    · refine ⟨(1, 1), -1, Or.inr rfl, ?_⟩
      intro t
      ext <;> simp [stdFace, Face.pos, side, rev, swapMate] <;> ring
    · refine ⟨(0, 1), -1, Or.inr rfl, ?_⟩
      intro t
      ext <;> simp [stdFace, Face.pos, side, rev, swapMate] <;> ring
  connected := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨0, by decide⟩
    · exact Relation.ReflTransGen.single ⟨0, by decide⟩
    · exact Relation.ReflTransGen.refl

def f0 : Fin S.n := ⟨0, by simp [S]⟩
def f1 : Fin S.n := ⟨1, by simp [S]⟩
def v0 : Delta := ⟨(0, 0), by norm_num⟩
def v1 : Delta := ⟨(1, 0), by norm_num⟩

lemma seam_v0_v1 : point S f1 v0 = point S f0 v1 := by
  apply Quot.sound
  refine ⟨(f1, 0), ⟨0, by norm_num⟩, ?_, ?_⟩
  · ext <;> simp [side, v0]
  · ext <;> simp [S, swapMate, side, rev, v1, f0, f1]

lemma euclid_nonneg (p q : Plane) : 0 ≤ euclid p q :=
  Real.sqrt_nonneg _

lemma euclid_symm (p q : Plane) : euclid p q = euclid q p := by
  simp only [euclid]
  congr 1
  ring

lemma chain_nonneg {P : Pattern} {x y : Surface P} {a : ℝ} (h : Chain P x y a) : 0 ≤ a := by
  induction h with
  | line i p q => exact euclid_nonneg _ _
  | join _ _ ha hb => exact add_nonneg ha hb

lemma chain_symm {P : Pattern} {x y : Surface P} {a : ℝ} (h : Chain P x y a) : Chain P y x a := by
  induction h with
  | line i p q =>
    rw [euclid_symm]
    exact Chain.line i q p
  | join _ _ ha hb =>
    rw [add_comm]
    exact Chain.join hb ha

lemma stdFace_pos (p : Delta) : stdFace.pos p = p.val := by
  ext <;> simp [Face.pos, stdFace]

lemma euclid_v0_le_one (p : Delta) : euclid (stdFace.pos p) (stdFace.pos v0) ≤ 1 := by
  rw [stdFace_pos, stdFace_pos]
  simp only [euclid, v0, sub_zero]
  have h1 := p.property.1
  have h2 := p.property.2.1
  have h3 := p.property.2.2
  have hsq : p.val.1 ^ 2 + p.val.2 ^ 2 ≤ 1 := by nlinarith
  exact Real.sqrt_le_one.mpr hsq

lemma euclid_v1_v0 : euclid (stdFace.pos v1) (stdFace.pos v0) = 1 := by
  rw [stdFace_pos, stdFace_pos]
  simp [euclid, v0, v1]

lemma chain_to_base (x : Surface S) : ∃ a : ℝ, a ≤ 2 ∧ Chain S x (point S f0 v0) a := by
  induction x using Quot.ind with
  | _ y =>
  rcases y with ⟨⟨i, hi⟩, p⟩
  have hi' : i = 0 ∨ i = 1 := by
    change i < 2 at hi
    omega
  rcases hi' with rfl | rfl
  · refine ⟨euclid (stdFace.pos p) (stdFace.pos v0), ?_, ?_⟩
    · exact (euclid_v0_le_one p).trans (by norm_num)
    · exact Chain.line f0 p v0
  · have h1 : Chain S (point S f1 p) (point S f1 v0) (euclid (stdFace.pos p) (stdFace.pos v0)) :=
      Chain.line f1 p v0
    have h2 : Chain S (point S f0 v1) (point S f0 v0) (euclid (stdFace.pos v1) (stdFace.pos v0)) :=
      Chain.line f0 v1 v0
    rw [seam_v0_v1] at h1
    refine ⟨euclid (stdFace.pos p) (stdFace.pos v0) + euclid (stdFace.pos v1) (stdFace.pos v0),
      ?_, Chain.join h1 h2⟩
    have := euclid_v0_le_one p
    have := euclid_v1_v0
    linarith

lemma rho_le (r : ℝ) (hr : 0 < r) (x y : Surface S) : rho S r x y ≤ 4 * r := by
  obtain ⟨a, ha, hca⟩ := chain_to_base x
  obtain ⟨b, hb, hcb⟩ := chain_to_base y
  have hcab : Chain S x y (a + b) := Chain.join hca (chain_symm hcb)
  have hbdd : BddBelow {c | Chain S x y c} := ⟨0, fun c hc => chain_nonneg hc⟩
  have hle : sInf {c | Chain S x y c} ≤ a + b := csInf_le hbdd hcab
  have : sInf {c | Chain S x y c} ≤ 4 := by linarith
  dsimp [rho]
  nlinarith

end OMA.P_mo_182255

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182255.main) := by
  intro hmain
  obtain ⟨K, hKpos, hK⟩ := hmain OMA.P_mo_182255.S
  have hK' := hK OMA.P_mo_182255.S ⟨Homeomorph.refl _⟩ (K / 16) (by linarith)
  obtain ⟨w, hKw, hwpos, L, hLpos, f, hf⟩ := hK'
  let h : Set.Ioo (0 : ℝ) w := ⟨K / 4, by linarith, by linarith⟩
  let k : Set.Ioo (0 : ℝ) w := ⟨3 * K / 4, by linarith, by linarith⟩
  have hmem := (hf 0 0 h k).1
  obtain ⟨m, hm⟩ := hmem
  have hdist_ge : K / 2 ≤ euclid (0, h.val) (0 + (m : ℝ) * L, k.val) := by
    simp only [euclid, h, k]
    have hsq : (K / 2) ^ 2 ≤ (0 - (0 + (m : ℝ) * L)) ^ 2 + (K / 4 - 3 * K / 4) ^ 2 := by
      nlinarith
    calc K / 2 = Real.sqrt ((K / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt ((0 - (0 + (m : ℝ) * L)) ^ 2 + (K / 4 - 3 * K / 4) ^ 2) :=
        Real.sqrt_le_sqrt hsq
  have hrho_le : rho OMA.P_mo_182255.S (K / 16) (f 0 h) (f 0 k) ≤ 4 * (K / 16) :=
    OMA.P_mo_182255.rho_le (K / 16) (by linarith) (f 0 h) (f 0 k)
  linarith
