import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

noncomputable section

-- ==== EHP.NonicLogMajorant
section
namespace EHP

/-- The triangle inequality applied to degree nine in H - 1 - log H,
where H has constant coefficient 1 and its linear coefficient vanishes. -/
def nonicLogMajorant (a b c d e f : ℝ) : ℝ :=
  a*f + b*e + c*d + a^2*d + 2*a*b*c + b^3/3 + a^3*b

/-- Upper bound with a multiplier m on a rectangle for the two lowest modes. -/
def nonicLogEnvelope {R : Type*} [Field R] (l u v w m : R) : R :=
  w^3/3 + u^3*w + m*(1-l^2-v^2) + (u^2+w^2)/(4*m) +
    (m*(4*u^2*w^2+u^4)+2*u^3*w)/(4*m^2-1)

private theorem linear_quadratic_upper (m x y : ℝ) (hm : 0 < m) :
    x*y ≤ m*y^2 + x^2/(4*m) := by
  have h : 0 ≤ (2*m*y-x)^2/(4*m) := by positivity
  calc
    x*y ≤ x*y+(2*m*y-x)^2/(4*m) := le_add_of_nonneg_right h
    _ = _ := by field_simp; ring

/-- The two cross terms involving the middle modes are estimated together. -/
private theorem coupled_quadratic_upper (m u v c d : ℝ) (hm : 1/2 < m) :
    c*d + u*c + v*d ≤ m*(c^2+d^2) +
      (m*(u^2+v^2)+u*v)/(4*m^2-1) := by
  have hp : 0 < m-1/2 := by linarith
  have hq : 0 < m+1/2 := by linarith
  have hD : 0 < 4*m^2-1 := by nlinarith only [mul_pos hp hq]
  have hplus := linear_quadratic_upper (m-1/2) (u+v) (c+d) hp
  have hminus := linear_quadratic_upper (m+1/2) (u-v) (c-d) hq
  have he :
      ((u+v)^2/(4*(m-1/2))+(u-v)^2/(4*(m+1/2)))/2 =
      (m*(u^2+v^2)+u*v)/(4*m^2-1) := by
    rw [show 4*(m-1/2) = 2*(2*m-1) by ring,
      show 4*(m+1/2) = 2*(2*m+1) by ring,
      show 4*m^2-1 = (2*m-1)*(2*m+1) by ring]
    have hp' : 2*m-1 ≠ 0 := by linarith
    have hq' : 2*m+1 ≠ 0 := by linarith
    field_simp [hp',hq']
    ring
  rw [←he]
  linarith only [hplus,hminus]

theorem nonicLogMajorant_le_envelope {a b c d e f l u v w m : ℝ}
    (henergy : a^2+b^2+c^2+d^2+e^2+f^2 ≤ 1)
    (hl : 0 ≤ l) (hv : 0 ≤ v) (hla : l ≤ a) (hau : a ≤ u)
    (hvb : v ≤ b) (hbw : b ≤ w) (hm : 1/2 < m) :
    nonicLogMajorant a b c d e f ≤ nonicLogEnvelope l u v w m := by
  have hm₀ : 0 < m := by linarith
  have hab : 0 ≤ a := hl.trans hla
  have hbb : 0 ≤ b := hv.trans hvb
  have hu : 0 ≤ u := hab.trans hau
  have hw : 0 ≤ w := hbb.trans hbw
  have hD : 0 < 4*m^2-1 := by
    have h1 : (0:ℝ) < m - 1/2 := by linarith
    have h2 : (0:ℝ) < m + 1/2 := by linarith
    nlinarith only [mul_pos h1 h2]
  have hcd := coupled_quadratic_upper m (2*a*b) (a^2) c d hm
  have hbe := linear_quadratic_upper m b e hm₀
  have haf := linear_quadratic_upper m a f hm₀
  have he' : c^2+d^2+e^2+f^2 ≤ 1-l^2-v^2 := by
    linarith only [henergy,pow_le_pow_left₀ hl hla 2,pow_le_pow_left₀ hv hvb 2]
  have hnum : (m*((2*a*b)^2+(a^2)^2)+(2*a*b)*a^2)/(4*m^2-1) ≤
      (m*(4*u^2*w^2+u^4)+2*u^3*w)/(4*m^2-1) := by
    apply div_le_div_of_nonneg_right _ hD.le
    calc
      _ = m*(4*a^2*b^2+a^4)+2*a^3*b := by ring
      _ ≤ _ := by gcongr
  have hab' : (a^2+b^2)/(4*m) ≤ (u^2+w^2)/(4*m) := by gcongr
  have hb3 : b^3/3+a^3*b ≤ w^3/3+u^3*w := by gcongr
  rw [add_div] at hab'
  unfold nonicLogMajorant nonicLogEnvelope
  linarith only [hcd,hbe,haf,hnum,hab',hb3,mul_le_mul_of_nonneg_left he' hm₀.le]

end EHP
end

-- ==== EHP.Certificates.NonicLogBoxes
section
namespace EHP.Certificates

/-- A subdivision of the square of possible values of the first two
coefficient moduli. A leaf either misses the energy ball or gives a
rational quadratic multiplier. -/
inductive NonicBoxProof
  | outside
  | bound (m : ℚ)
  | splitA (left right : NonicBoxProof)
  | splitB (left right : NonicBoxProof)
  deriving Inhabited

def NonicBoxProof.checks (l u v w : ℚ) : NonicBoxProof → Bool
  | .outside => decide (1 < l^2+v^2)
  | .bound m => decide (1/2 < m ∧ nonicLogEnvelope l u v w m ≤ 28/27)
  | .splitA left right =>
    left.checks l ((l+u)/2) v w && right.checks ((l+u)/2) u v w
  | .splitB left right =>
    left.checks l u v ((v+w)/2) && right.checks l u ((v+w)/2) w

theorem NonicBoxProof.sound {a b c d e f : ℝ}
    (henergy : a^2+b^2+c^2+d^2+e^2+f^2 ≤ 1) (tree : NonicBoxProof)
    (l u v w : ℚ) (hcheck : tree.checks l u v w)
    (hl : 0 ≤ (l:ℝ)) (hv : 0 ≤ (v:ℝ))
    (hla : (l:ℝ) ≤ a) (hau : a ≤ (u:ℝ))
    (hvb : (v:ℝ) ≤ b) (hbw : b ≤ (w:ℝ)) :
    nonicLogMajorant a b c d e f ≤ 28/27 := by
  induction tree generalizing l u v w with
  | outside =>
    have hh : (1:ℚ) < l^2+v^2 := of_decide_eq_true hcheck
    have hh' : (1:ℝ) < (l:ℝ)^2+(v:ℝ)^2 := by exact_mod_cast hh
    linarith only [henergy,hh',pow_le_pow_left₀ hl hla 2,pow_le_pow_left₀ hv hvb 2,
      sq_nonneg c,sq_nonneg d,sq_nonneg e,sq_nonneg f]
  | bound m =>
    have hh : 1/2 < m ∧ nonicLogEnvelope l u v w m ≤ 28/27 := of_decide_eq_true hcheck
    have hm := (Rat.cast_lt (K:=ℝ)).mpr hh.1
    push_cast at hm
    refine (nonicLogMajorant_le_envelope henergy hl hv hla hau hvb hbw hm).trans ?_
    have hq := (Rat.cast_le (K:=ℝ)).mpr hh.2
    push_cast [nonicLogEnvelope] at hq
    exact hq
  | splitA left right ihl ihr =>
    simp only [checks, Bool.and_eq_true] at hcheck
    obtain ⟨hleft,hright⟩ := hcheck
    have hmid : ((((l+u)/2:ℚ):ℝ))=((l:ℝ)+(u:ℝ))/2 := by push_cast; rfl
    by_cases ham : a ≤ (((l+u)/2:ℚ):ℝ)
    · exact ihl _ _ _ _ hleft hl hv hla ham hvb hbw
    · exact ihr _ _ _ _ hright (by rw [hmid]; linarith) hv (le_of_not_ge ham) hau hvb hbw
  | splitB left right ihl ihr =>
    simp only [checks, Bool.and_eq_true] at hcheck
    obtain ⟨hleft,hright⟩ := hcheck
    have hmid : ((((v+w)/2:ℚ):ℝ))=((v:ℝ)+(w:ℝ))/2 := by push_cast; rfl
    by_cases hbm : b ≤ (((v+w)/2:ℚ):ℝ)
    · exact ihl _ _ _ _ hleft hl hv hla hau hvb hbm
    · exact ihr _ _ _ _ hright hl (by rw [hmid]; linarith) hla hau (le_of_not_ge hbm) hbw

end EHP.Certificates
end

-- ==== EHP.Certificates.Generated.NonicLogBound
section
namespace EHP.Certificates

/-- Rational square covering generated by scripts/generate_nonic_log_boxes.py. -/
def nonicLogCover : NonicBoxProof :=
  (.splitA
  (.splitB
    (.splitA
      (.bound (5/8))
      (.splitB
        (.bound (5/8))
        (.splitA
          (.bound (3/4))
          (.splitB
            (.bound (3/4))
            (.splitA
              (.bound (3/4))
              (.splitB
                (.bound (3/4))
                (.bound (3/4))))))))
    (.splitA
      (.splitB
        (.bound (3/4))
        (.splitA
          (.splitB
            (.bound (5/8))
            (.bound (5/8)))
          (.splitB
            (.bound (3/4))
            (.bound (1)))))
      (.splitB
        (.splitA
          (.splitB
            (.bound (3/4))
            (.splitA
              (.bound (3/4))
              (.bound (1))))
          (.splitB
            (.splitA
              (.bound (1))
              (.splitB
                (.bound (1))
                (.bound (1))))
            (.splitA
              (.splitB
                (.bound (1))
                (.bound (1)))
              (.splitB
                (.bound (1))
                (.bound (5/4))))))
        (.splitA
          (.splitB
            (.splitA
              (.bound (1))
              (.bound (1)))
            (.bound (5/4)))
          (.splitB
            (.splitA
              (.bound (5/4))
              (.splitB
                (.bound (5/4))
                (.bound (5/4))))
            (.bound (2)))))))
  (.splitB
    (.splitA
      (.splitB
        (.splitA
          (.bound (3/4))
          (.splitB
            (.bound (3/4))
            (.splitA
              (.bound (1))
              (.bound (1)))))
        (.splitA
          (.splitB
            (.splitA
              (.bound (3/4))
              (.splitB
                (.bound (3/4))
                (.bound (1))))
            (.splitA
              (.splitB
                (.bound (1))
                (.bound (1)))
              (.splitB
                (.splitA
                  (.bound (1))
                  (.bound (1)))
                (.splitA
                  (.bound (1))
                  (.splitB
                    (.bound (1))
                    (.bound (1)))))))
          (.splitB
            (.splitA
              (.splitB
                (.bound (1))
                (.splitA
                  (.bound (1))
                  (.bound (1))))
              (.splitB
                (.bound (5/4))
                (.splitA
                  (.bound (1))
                  (.bound (5/4)))))
            (.splitA
              (.splitB
                (.splitA
                  (.bound (1))
                  (.bound (5/4)))
                (.splitA
                  (.splitB
                    (.bound (1))
                    (.bound (5/4)))
                  (.splitB
                    (.bound (5/4))
                    (.bound (5/4)))))
              (.splitB
                (.splitA
                  (.bound (5/4))
                  (.splitB
                    (.bound (5/4))
                    (.bound (5/4))))
                (.splitA
                  (.splitB
                    (.bound (5/4))
                    (.bound (5/4)))
                  (.splitB
                    (.bound (5/4))
                    (.bound (5/4)))))))))
      (.splitB
        (.splitA
          (.splitB
            (.bound (1))
            (.splitA
              (.bound (1))
              (.bound (5/4))))
          (.splitB
            (.bound (5/4))
            (.bound (2))))
        (.splitA
          (.splitB
            (.splitA
              (.splitB
                (.bound (5/4))
                (.splitA
                  (.bound (5/4))
                  (.bound (5/4))))
              (.splitB
                (.bound (5/4))
                (.bound (3/2))))
            (.splitA
              (.splitB
                (.splitA
                  (.bound (3/2))
                  (.bound (3/2)))
                (.splitA
                  (.bound (3/2))
                  (.bound (3/2))))
              (.splitB
                (.bound (2))
                (.bound (2)))))
          (.splitB
            (.splitA
              (.bound (2))
              (.bound (2)))
            (.splitA
              (.bound (3))
              .outside)))))
    (.splitA
      (.splitB
        (.splitA
          (.splitB
            (.splitA
              (.splitB
                (.splitA
                  (.bound (1))
                  (.bound (1)))
                (.splitA
                  (.bound (1))
                  (.bound (5/4))))
              (.splitB
                (.splitA
                  (.bound (5/4))
                  (.splitB
                    (.bound (1))
                    (.bound (5/4))))
                (.splitA
                  (.bound (5/4))
                  (.splitB
                    (.bound (5/4))
                    (.bound (5/4))))))
            (.splitA
              (.splitB
                (.splitA
                  (.bound (1))
                  (.bound (5/4)))
                (.bound (3/2)))
              (.splitB
                (.splitA
                  (.bound (5/4))
                  (.bound (3/2)))
                (.bound (2)))))
          (.splitB
            (.splitA
              (.splitB
                (.splitA
                  (.splitB
                    (.bound (5/4))
                    (.bound (5/4)))
                  (.splitB
                    (.bound (5/4))
                    (.bound (5/4))))
                (.splitA
                  (.splitB
                    (.bound (5/4))
                    (.bound (5/4)))
                  (.splitB
                    (.bound (5/4))
                    (.bound (5/4)))))
              (.splitB
                (.splitA
                  (.splitB
                    (.bound (5/4))
                    (.bound (3/2)))
                  (.splitB
                    (.bound (3/2))
                    (.bound (3/2))))
                (.splitA
                  (.bound (2))
                  (.bound (2)))))
            (.splitA
              (.splitB
                (.splitA
                  (.bound (3/2))
                  (.bound (3/2)))
                (.bound (2)))
              (.splitB
                (.bound (2))
                (.bound (2))))))
        (.splitA
          (.splitB
            (.splitA
              (.splitB
                (.bound (5/4))
                (.bound (5/4)))
              (.bound (2)))
            .outside)
          (.splitB
            (.bound (4))
            .outside)))
      (.splitB
        (.splitA
          (.splitB
            (.splitA
              (.splitB
                (.splitA
                  (.bound (2))
                  (.bound (2)))
                (.bound (2)))
              (.splitB
                (.bound (2))
                (.bound (2))))
            (.splitA
              (.bound (3))
              .outside))
          .outside)
        .outside))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem nonicLogCover_checked : nonicLogCover.checks 0 1 0 1 := by decide +kernel

end EHP.Certificates

namespace EHP

theorem nonicLogMajorant_le {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^2+b^2+c^2+d^2+e^2+f^2 ≤ 1) : nonicLogMajorant a b c d e f ≤ 28/27 := by
  have ha' : a ≤ 1 := by
    nlinarith only [h, sq_nonneg b, sq_nonneg c, sq_nonneg d,
      sq_nonneg e, sq_nonneg f, sq_nonneg (a-1)]
  have hb' : b ≤ 1 := by
    nlinarith only [h, sq_nonneg a, sq_nonneg c, sq_nonneg d,
      sq_nonneg e, sq_nonneg f, sq_nonneg (b-1)]
  exact Certificates.NonicBoxProof.sound h _ _ _ _ _ Certificates.nonicLogCover_checked
    (by norm_num) (by norm_num) (by simpa using ha) (by simpa using ha')
    (by simpa using hb) (by simpa using hb')

end EHP
end

end

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro a b c d e f ha hb _ _ _ _ h
  exact EHP.nonicLogMajorant_le ha hb h
