import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! Four-cycle supersaturation on the upper side of the hexagon problem. -/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, (cycleGraph 6).Free G →
    ∀ E : Finset (Fin n × Fin n),
    (∀ {x u v y}, G.Adj x u → G.Adj u v → G.Adj v y →
      x≠v → y≠u → x≠y → (x,y)∈E) → ∀ {D : ℝ}, 0<D →
    6*(G.edgeFinset.card:ℝ)*D^2 ≤ E.card+2*n*D^3+
      D*((61141/100000:ℝ)*(G.labelledCopyCount (cycleGraph 4):ℝ)+(12*(61141/100000:ℝ)+108)*G.edgeFinset.card)

def H2 : Prop :=
  let C := 3 * (Real.sqrt 5 - 2) / (Real.sqrt 5 - 1) ^ (4/3 : ℝ)
  let cost := fun n : ℕ => (n : ℝ) ^ (4/3 : ℝ)
  let weight := fun n : ℕ => 1 + Real.log ((n : ℝ) + 1)
  ∀ a : ℝ, C < a → ∃ b : ℝ, 0 < b ∧ 2*(1-(1/2:ℝ)^(1/3:ℝ))*b < 2*a-1 ∧
    ∃ t z : ℝ, 0<t ∧ 1+2*t^3+t*(61141/100000)*z < 6*a*t^2 ∧
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (cycleGraph 6).Free G → G.edgeFinset.card = extremalNumber n (cycleGraph 6) →
    (∀ S : Finset (Fin n),
      (((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) / cost S.card) * weight S.card ≤
        ((G.edgeFinset.card : ℝ) / cost n) * weight n) →
    (∀ h : Fin n → ℕ,
      let c := fun v z => (G.neighborFinset v ∩ G.neighborFinset z).card
      let Z := fun v => Finset.univ.filter (fun z => z ≠ v ∧ h v < c v z)
      b*cost n < (∑ v, (h v:ℝ)) +
        ∑ v, (∑ z ∈ Z v, (c v z:ℝ)*((c v z-h v:ℕ):ℝ))/(G.degree v:ℝ)) →
    2*b^2*(n:ℝ)^(5/3:ℝ) < G.labelledCopyCount (cycleGraph 4) →
    z*(n:ℝ)^(5/3:ℝ) < G.labelledCopyCount (cycleGraph 4) →
    (G.edgeFinset.card : ℝ) ≤ a * cost n

theorem necessary (finite_bound : H1) {a b t : ℝ} (ha : 0<a) (ht : 0<t)
    (hb : 1+2*t^3+t*(61141/100000:ℝ)*b < 6*a*t^2) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (cycleGraph 6).Free G →
      a*(n:ℝ)^(4/3:ℝ) < G.edgeFinset.card →
      b*(n:ℝ)^(5/3:ℝ) < G.labelledCopyCount (cycleGraph 4) := by
  classical
  let T := 12*(61141/100000:ℝ)+108
  let g := 6*a*t^2-(1+2*t^3+t*(61141/100000:ℝ)*b)
  have gp : 0<g := sub_pos.mpr hb
  have Tp : 0<T := by norm_num [T]
  have tow : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [tow.eventually_gt_atTop (T/(6*t)), tow.eventually_gt_atTop (a*t*T/g),
    eventually_ge_atTop (1:ℕ)] with n h₁ h₂ hn
  intro G hf high
  let r := (n:ℝ)^(1/3:ℝ)
  have np : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have rp : 0<r := Real.rpow_pos_of_pos np _
  have rcube : r^3 = n := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast np.le]
    norm_num
  have pow {k : ℕ} : (n:ℝ)^((k:ℝ)/3) = r^k := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast np.le]
    congr 1
    ring
  have e₄ : (n:ℝ)^(4/3:ℝ) = r^4 := pow (k:=4)
  have e₅ : (n:ℝ)^(5/3:ℝ) = r^5 := pow (k:=5)
  have dpos : 0<t*r := mul_pos ht rp
  have bound := finite_bound hf (univ : Finset (Fin n × Fin n))
    (fun _ _ _ _ _ _ => mem_univ _) dpos
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at bound
  change 6*(G.edgeFinset.card:ℝ)*(t*r)^2 ≤ (n:ℝ)*n+2*n*(t*r)^3+
    t*r*((61141/100000:ℝ)*(G.labelledCopyCount (cycleGraph 4):ℝ)+T*G.edgeFinset.card) at bound
  rw [← rcube] at bound
  have margin := (div_lt_iff₀ gp).1 h₂
  change a*t*T < r*g at margin
  have factor : 0<6*(t*r)^2-t*r*T := by
    have h := (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<6) ht)).1 h₁
    change T<r*(6*t) at h
    nlinarith only [mul_pos dpos (sub_pos.mpr h)]
  rw [e₄] at high
  rw [e₅]
  by_contra! low
  have hi := mul_lt_mul_of_pos_right high factor
  have lo := mul_le_mul_of_nonneg_left low (mul_nonneg dpos.le (by norm_num : 0≤(61141/100000:ℝ)))
  have mt := mul_lt_mul_of_pos_right margin (pow_pos rp 5)
  dsimp only [g] at mt
  have contradiction : (0:ℝ)<0 := by
    linear_combination bound + hi + lo + mt
  exact (lt_irrefl 0) contradiction

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro finite_bound h a ha
  obtain ⟨b,bp,hb,t,z,tp,hz,test⟩ := h a ha
  refine ⟨b,bp,hb,?_⟩
  have cp : 0 < 3 * (Real.sqrt 5 - 2) / (Real.sqrt 5 - 1) ^ (4/3 : ℝ) := by
    have hs : (2:ℝ)<Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)] <;> norm_num
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hs)) (Real.rpow_pos_of_pos (by linarith) _)
  filter_upwards [test,necessary finite_bound (cp.trans ha) tp hz] with n base many
  intro G hf he rec mass squares
  by_contra! high
  exact high.not_ge (base G hf he rec mass squares (many G hf high))

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
