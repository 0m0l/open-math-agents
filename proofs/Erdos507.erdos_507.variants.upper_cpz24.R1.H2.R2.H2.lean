import OMAReductions.R_Erdos507_erdos_507_variants_upper_cpz24_R1_H2_R2

/-!
# Selecting a dense phase-space box

Any box containing two indices has uv at least a quarter of the
off-diagonal separation. Thus the infimum of uv divided by population
to the power 2/3 is positive, and a factor-two minimizer exists.

Credit: @ihor-sokoliuk
-/

namespace OMA.E507PhaseSelection

open Finset

lemma residual_bound {a b s A B x y z u v : ℝ} (hv : 0 < v)
    (ha : |a-x| ≤ u) (hb : |b-y-z*(a-x)| ≤ u*v)
    (hA : |A-x| ≤ u) (hB : |B-y-z*(A-x)| ≤ u*v) (hs : |s-z| ≤ v) :
    |b-B-s*(a-A)| ≤ 4*(u*v) := by
  have hdx : |a-A| ≤ 2*u := by
    rw [show a-A = (a-x)-(A-x) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hdy : |(b-y-z*(a-x))-(B-y-z*(A-x))| ≤ 2*(u*v) :=
    (abs_sub _ _).trans (by linarith)
  have hprod : |(s-z)*(a-A)| ≤ v*(2*u) := by
    rw [abs_mul]
    exact mul_le_mul hs hdx (abs_nonneg _) hv.le
  rw [show b-B-s*(a-A) = (b-y-z*(a-x))-(B-y-z*(A-x))-(s-z)*(a-A) by ring]
  exact (abs_sub _ _).trans (by linarith)

lemma population_pos {I : Type} {T : Finset I} (h : 2 ≤ T.card) :
    0 < (T.card : ℝ)^((2:ℝ)/3) := by
  have : 0 < T.card := by omega
  positivity

end OMA.E507PhaseSelection

open OMA.E507PhaseSelection Finset

theorem OMA.solution : OMA.R_Erdos507_erdos_507_variants_upper_cpz24_R1_H2_R2.H2 := by
  intro I T hT a b s hb δ hδ hsep
  let costs : Set ℝ := {c | ∃ R ⊆ T, 2 ≤ R.card ∧
    ∃ x y z u v : ℝ, 0 < u ∧ 0 < v ∧
      (∀ i ∈ R, |a i - x| ≤ u ∧ |b i - y - z*(a i-x)| ≤ u*v ∧ |s i - z| ≤ v) ∧
      c = u*v / (R.card : ℝ)^((2:ℝ)/3)}
  have hnon : costs.Nonempty :=
    ⟨_,T,Subset.refl T,hT,0,0,0,1,1,zero_lt_one,zero_lt_one,by simpa using hb,rfl⟩
  have hpT := population_pos hT
  have hlower : ∀ c ∈ costs, δ/4 / (T.card : ℝ)^((2:ℝ)/3) ≤ c := by
    rintro c ⟨R,hRT,hR,x,y,z,u,v,hu,hv,hbox,rfl⟩
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1 < R.card from hR)
    obtain ⟨h1,h2,_⟩ := hbox i hi
    obtain ⟨h3,h4,h5⟩ := hbox j hj
    have hbound := (hsep i (hRT hi) j (hRT hj) hij).trans
      (residual_bound hv h1 h2 h3 h4 h5)
    have hcard : (R.card : ℝ)^((2:ℝ)/3) ≤ (T.card : ℝ)^((2:ℝ)/3) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast card_le_card hRT) (by norm_num)
    exact div_le_div₀ (by positivity) (by linarith) (population_pos hR) hcard
  have hpos : 0 < sInf costs :=
    lt_of_lt_of_le (by positivity) (le_csInf hnon hlower)
  obtain ⟨c,⟨S,hST,hS,x,y,z,u,v,hu,hv,hbox,rfl⟩,hsmall⟩ :=
    exists_lt_of_csInf_lt hnon (show sInf costs < 2 * sInf costs by linarith)
  refine ⟨S,hST,hS,x,y,z,u,v,hu,hv,hbox,?_⟩
  intro R hRT hR X Y Z U V hU hV hbox'
  have hle : sInf costs ≤ U*V / (R.card : ℝ)^((2:ℝ)/3) :=
    csInf_le ⟨_,hlower⟩ ⟨R,hRT,hR,X,Y,Z,U,V,hU,hV,hbox',rfl⟩
  have h := hsmall.le.trans (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_div_assoc, div_le_div_iff₀ (population_pos hS) (population_pos hR)] at h
  exact h
