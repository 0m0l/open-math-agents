import OMAStatements.S_arxiv_2409_00805
import Mathlib

-- Credit: @pankajarm
namespace OMA.S_arxiv_2409_00805

lemma theta_mem (r : ℕ) (z : ℂˣ × ℂˣ) (hz : z ∈ SpinCenter r) (e : ℤ) :
    (z.1, z.2 * z.1 ^ e) ∈ SpinCenter r := by
  obtain ⟨h1, h2⟩ := hz
  refine ⟨h1, ?_⟩
  change (z.2 * z.1 ^ e) ^ 2 = z.1 ^ r
  rw [mul_pow, h2, ← zpow_natCast (z.1 ^ e), ← zpow_mul, mul_comm e, zpow_mul,
    zpow_natCast, h1, one_zpow, mul_one]

noncomputable def thetaE (r : ℕ) : SpinCenter r ≃* SpinCenter r where
  toFun z := ⟨(z.val.1, z.val.2 * z.val.1 ^ (-1 : ℤ)), theta_mem r z.val z.property _⟩
  invFun z := ⟨(z.val.1, z.val.2 * z.val.1 ^ (1 : ℤ)), theta_mem r z.val z.property _⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_mul' x y := by
    ext <;> simp [mul_comm, mul_left_comm, mul_assoc]

end OMA.S_arxiv_2409_00805

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_00805.main := by
  intro r hr
  refine ⟨OMA.S_arxiv_2409_00805.thetaE r, fun z => by
    simp [OMA.S_arxiv_2409_00805.thetaE], fun z hz => by
    ext <;> simp [OMA.S_arxiv_2409_00805.thetaE, hz], ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ 2 = (-1 : ℂ) ^ r := ⟨Complex.I ^ r, by
    rw [← pow_mul, mul_comm, pow_mul, Complex.I_sq]⟩
  have hc0 : c ≠ 0 := by
    rintro rfl; simp at hc
    exact pow_ne_zero _ (by norm_num) hc.symm
  let u : ℂˣ := Units.mk0 c hc0
  refine ⟨⟨(-1, u), ?_, ?_⟩, rfl, ?_⟩
  · simp
  · ext; simp [u, hc]
  · intro h
    have := congrArg (fun z : OMA.S_arxiv_2409_00805.SpinCenter r => (z.val.2 : ℂ)) h
    simp [OMA.S_arxiv_2409_00805.thetaE, u] at this
    apply hc0
    linear_combination (-1/2 : ℂ) * this
