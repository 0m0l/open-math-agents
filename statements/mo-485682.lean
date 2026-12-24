import Mathlib

/- MO 485682. Given the computed zeros with multiplicities, how to bound
   cancellation throughout a range in reasonable time? Compute a two-sided
   enclosure for the largest |S_T(x)| / sqrt x. The range is arbitrary:
   take a = log(10^19), a + N h = log(T^2 log^2 T) for the example.

   In exact arithmetic the recipe uses p positive-sign DFTs of length M.
   Scatter each of n inputs into one bin for each moment (successive powers),
   FFT each array, then combine the first N+1 outputs pointwise. For dyadic
   M >= 2πN this costs O(p (n + M log M)) scalar operations including phase setup.
   Take h small enough that n h is within the desired mesh tolerance.
   No sampled cancellation or exceptional-set hypothesis is needed. -/

noncomputable section
namespace OMA.S_mo_485682
open Finset

def zerosUpTo (T : ℝ) (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ 0 < |s.im| ∧ |s.im| ≤ T

def table {n : ℕ} (T : ℝ) (z : Fin n → ℂ) : Prop :=
  (∀ s, zerosUpTo T s ↔ ∃ i, z i = s) ∧
  ∀ s, zerosUpTo T s →
    (univ.filter fun i => z i = s).card = analyticOrderNatAt riemannZeta s

def S {n : ℕ} (z : Fin n → ℂ) (x : ℝ) : ℂ :=
  ∑ i, (x : ℂ) ^ z i / z i

def wave (t : ℝ) : ℂ := Complex.exp (Complex.I * t)
def step (M : ℕ) : ℝ := 2 * Real.pi / M
def bin (M : ℕ) (h : ℝ) (s : ℂ) : ℕ :=
  ⌊(s.im * h + Real.pi) / step M⌋₊
def remPhase (M : ℕ) (h : ℝ) (s : ℂ) : ℂ :=
  Complex.I * ((s.im * h + Real.pi - bin M h s * step M : ℝ) : ℂ)

def moment {n : ℕ} (z : Fin n → ℂ) (a h : ℝ) (M j b : ℕ) : ℂ :=
  ∑ i ∈ univ.filter (fun i => bin M h (z i) = b),
    wave ((z i).im * a) / z i * remPhase M h (z i) ^ j

def dft (M : ℕ) (v : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ b ∈ range M, v b * wave (k * (b * step M))

def estimate {n : ℕ} (z : Fin n → ℂ) (a h : ℝ) (M p k : ℕ) : ℝ :=
  ‖∑ j ∈ range p, dft M (moment z a h M j) k * ((k : ℂ)^j / j.factorial)‖

def peak {n : ℕ} (z : Fin n → ℂ) (a h : ℝ) (N M p : ℕ) : ℝ :=
  (range (N+1)).sup' (by simp) (estimate z a h M p)

def err {n : ℕ} (z : Fin n → ℂ) (p : ℕ) : ℝ :=
  (∑ i, ‖z i‖⁻¹) * ((p.succ : ℝ) * ((p.factorial : ℝ) * p)⁻¹)

def enclosure : Prop := ∀ (T : ℝ) (n : ℕ) (z : Fin n → ℂ),
    (∀ s, zerosUpTo T s → s.re = 1 / 2) → table T z →
    ∀ (a h : ℝ) (N M p : ℕ), 0 < h → T * h < Real.pi →
    0 < M → (N : ℝ) * step M ≤ 1 → 0 < p →
    (∀ x : ℝ, Real.exp a ≤ x → x ≤ Real.exp (a + N * h) →
      ‖S z x‖ ≤ Real.sqrt x * (peak z a h N M p + err z p + n * h)) ∧
    (∃ x : ℝ, Real.exp a ≤ x ∧ x ≤ Real.exp (a + N * h) ∧
      Real.sqrt x * (peak z a h N M p - err z p) ≤ ‖S z x‖)

def gridN (T L ε : ℝ) (n : ℕ) : ℕ := ⌈|T| * L + 2 * n * L / ε⌉₊ + 1
def depth (N : ℕ) : ℕ := Nat.clog 2 (8 * N)
def orderP {n : ℕ} (z : Fin n → ℂ) (ε : ℝ) : ℕ :=
  2 * Nat.clog 2 ⌈8 * (∑ i, ‖z i‖⁻¹) / ε⌉₊ + 1

/- Materialized arrays with shared subarrays. Each FFT node forms all
   outputs from two half transforms, one multiply and one add per output.
   The second projection counts these operations after twiddle setup. -/
def fft : ℕ → (ℕ → ℂ) → (ℕ → ℂ) × ℕ
  | 0, v => (fun _ => v 0, 0)
  | d+1, v =>
    let e := fft d (fun b => v (2*b))
    let o := fft d (fun b => v (2*b+1))
    (fun k => e.1 (k % 2^d) + o.1 (k % 2^d) * wave (k * step (2^(d+1))),
     e.2 + o.2 + 2 * 2^(d+1))

def weight (s : ℂ) (a h : ℝ) (M : ℕ) : ℕ → ℂ
  | 0 => wave (s.im * a) / s
  | j+1 => weight s a h M j * remPhase M h s

/- Each singleton contributes a single indexed accumulator update.
   Advance each weight once per row, including an unused final advance. -/
def scatter {n : ℕ} (z : Fin n → ℂ) (a h : ℝ) (M j : ℕ) : ℕ → ℂ :=
  ∑ i, Pi.single (bin M h (z i)) (weight (z i) a h M j)

def batch {n : ℕ} (z : Fin n → ℂ) (a h : ℝ) (d j : ℕ) :=
  fft d (scatter z a h (2^d) j)

def coeff (k : ℕ) : ℕ → ℂ
  | 0 => 1
  | j+1 => coeff k j * k / (j+1 : ℕ)

def fastPeak {n : ℕ} (z : Fin n → ℂ) (a h : ℝ) (N d p : ℕ) : ℝ :=
  (range (N+1)).sup' (by simp) fun k =>
    ‖∑ j ∈ range p, (batch z a h d j).1 k * coeff k j‖

/- Charge M zero writes per row. Each output advances coeff by multiply/divide
   and accumulates by multiply/add per row, then one norm and one max.
   Excludes initial weights, phases, indices and scalar error setup. -/
def work {n : ℕ} (z : Fin n → ℂ) (a h : ℝ) (N d p : ℕ) : ℕ :=
  (∑ j ∈ range p, (2^d + (∑ _i : Fin n, 2) + (batch z a h d j).2)) +
    ∑ _k ∈ range (N+1), (4*p + 2)

/- Unit-cost exact real/complex model for the transform pipeline, given
   grid parameters. At each length, budget two operations for step and
   three per twiddle (two products and exp), shared across nodes and rows.
   Per zero: four for the shifted bin including floor, three for the
   residual reusing the shifted phase, four for the initial weight.
   Index arithmetic and lookup are free. This is not a bit-cost bound. -/
def twiddleWork : ℕ → ℕ
  | 0 => 2
  | d+1 => twiddleWork d + 2 + 3 * 2^(d+1)

def totalWork {n : ℕ} (z : Fin n → ℂ) (a h : ℝ) (N d p : ℕ) : ℕ :=
  twiddleWork d + (∑ _i : Fin n, (4 + 3 + 4)) + work z a h N d p

def below {n : ℕ} (z : Fin n → ℂ) (a L B : ℝ) : Prop :=
  ∀ x : ℝ, Real.exp a ≤ x → x ≤ Real.exp (a + L) → ‖S z x‖ ≤ Real.sqrt x * B

theorem main : enclosure ∧
    (∀ (T : ℝ) (n : ℕ) (z : Fin n → ℂ),
    (∀ s, zerosUpTo T s → s.re = 1 / 2) → table T z →
    ∀ (a L ε : ℝ), 0 < L → 0 < ε →
    let N := gridN T L ε n
    let h := L / N
    let d := depth N
    let M : ℕ := 2^d
    let p := orderP z ε
    let U := fastPeak z a h N d p + err z p + n * h
    0 < h ∧ T * h < Real.pi ∧ 0 < M ∧ (N : ℝ) * step M ≤ 1 ∧
    0 < p ∧ (N : ℝ) * h = L ∧ N + 1 ≤ M ∧ 2 * err z p + n * h ≤ ε ∧
    (∀ j < p, scatter z a h M j = moment z a h M j ∧
      (batch z a h d j).1 = dft M (moment z a h M j) ∧
      (batch z a h d j).2 = 2 * M * d) ∧
    work z a h N d p ≤ p * (2*n + M * (2*d + 7)) ∧
    totalWork z a h N d p ≤ p * (13*n + M * (2*d + 15)) ∧
    fastPeak z a h N d p = peak z a h N M p ∧
    below z a L U ∧ (∀ B : ℝ, below z a L (B - ε) → U ≤ B) ∧
    (∀ B : ℝ, U ≤ B → below z a L B)) := by sorry

end OMA.S_mo_485682
