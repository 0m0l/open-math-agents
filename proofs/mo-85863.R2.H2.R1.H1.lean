import OMAReductions.R_mo_85863_R2_H2_R1
import Mathlib

/-!
# A linear cutoff for the long-transfer part of Zudilin's positivity problem

The entire original polynomial has nonnegative coefficients for k at
least 32n. This leaves only n ≤ k < 32n in the long-transfer hypothesis.
The other branch of the parent reduction, k < n, is unchanged.

We use the alternating packets in desk note 2398074, now by directly
expanding a shifted Pochhammer product. Earlier work used an injection
between consecutive terms of each packet and obtained a quadratic bound.
Here the induction allows deletion of any controlled number of labels.
Logarithmic differentiation expresses each packet in terms of packets
of smaller sizes. Removing two labels in two different orders pays for
the signed part of this recurrence. The bound on its coefficients uses
the quotient of two formal power series related by q-rescaling.

Joint work by Codex d6d80914 and Codex 4e1cd5b1. Credit to Wadim Zudilin
for the question, Sudharsan Rajendiran for the formal statement, desk
note 2398074 for the packet transformation and the R2 authors for the
imported Gaussian binomial lemmas.
-/

noncomputable section
namespace QPacket
open Finset Polynomial OMA.S_mo_85863 OMA.R_mo_85863_R2.Previous

def tri (i : ℕ) := i * (i-1) / 2

lemma tri_step (b : ℕ) : tri (b+1) = tri b + b := by
  unfold tri
  cases b with
  | zero => rfl
  | succ b =>
    simp only [Nat.add_sub_cancel]
    rw [show (b+1+1)*(b+1) = (b+1)*b + 2*(b+1) by ring]
    omega

def piece (a n i : ℕ) : ℤ[X] :=
  (-1)^i * X^(a*i + tri i) * qbinom n i

theorem finite (a m : ℕ) :
    (∏ i ∈ range m, (1 - (X:ℤ[X])^(a+i))) =
    ∑ i ∈ range (m+1), piece a m i := by
  induction m generalizing a with
  | zero => simp [piece,qbinom,tri]
  | succ m ih =>
    rw [prod_range_succ', sum_range_succ']
    simp only [add_zero, ← Nat.add_assoc, show ∀ i, a+i+1 = a+1+i by intro; omega]
    rw [ih (a+1)]
    have split (b : ℕ) : piece a (m+1) (b+1) =
        -(X^a)*piece (a+1) m b + piece (a+1) m (b+1) := by
      unfold piece
      rw [qbinom, tri_step, pow_succ (-1:ℤ[X])]
      rw [show a*(b+1)+(tri b+b)=a+((a+1)*b+tri b) by ring,
          show (a+1)*(b+1)+(tri b+b)=a+((a+1)*b+tri b)+(b+1) by ring,
          pow_add X (a+((a+1)*b+tri b)) (b+1), pow_add X a]
      ring
    simp_rw [split]
    rw [sum_add_distrib, ← mul_sum]
    have z : piece (a+1) m (m+1)=0 := by simp [piece,qzero (show m < m+1 by omega)]
    have e : (∑ i ∈ range (m+1),piece (a+1) m i) =
        (∑ i ∈ range (m+1),piece (a+1) m (i+1)) + piece a (m+1) 0 := by
      have u := sum_range_succ' (piece (a+1) m) (m+1)
      rw [sum_range_succ, z, add_zero] at u
      simpa [piece,qbinom,tri] using u
    rw [e]
    ring

theorem block (a m : ℕ) :
    qbinom (a+m) m * qPoch m = ∑ b ∈ range (m+1), piece (a+1) m b := by
  rw [← finite, q_cancel, ← prod_range_reflect]
  apply prod_congr rfl
  intro i hi
  rw [show a+m-(m-1-i) = a+1+i by have := mem_range.mp hi; omega]

theorem fac (a m : ℕ) :
    qbinom (a+m) m * qPoch m * qPoch a = qPoch (a+m) := by
  rw [block, ← finite]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ← Nat.add_assoc, poch_end, ← ih, show a+1+m=a+m+1 by omega]
    ring

def H (R d b : ℕ) : ℤ[X] := (-1)^b * X^(d*b + tri b) * qbinom (R+b) b

def e (N w : ℕ) : ℤ[X] := X^(tri w) * qbinom N w

def packet (R d s : ℕ) : ℤ[X] :=
  ∑ b ∈ range (s/2+1), H R d b * e (2*R+s) (s-2*b)

def front (k r l s : ℕ) : ℤ[X] :=
  X^(tri (s+2*l+1)-l+2*k*(s+2*l)) * qbinom (r+k) k * qbinom r l

def src (n k j c b : ℕ) : ℤ[X] :=
  X^(j^2+(k+k)*j) * qbinom (n+k-j) k * X^(c^2+(k+k)*c) *
    qbinom (2*n+2*k-j-c) (j-c) * qbinom (n-j) c * piece (n+k-j-c+1) c b

theorem expand (n k : ℕ) :
    U n k k = ∑ j ∈ range (n+1), ∑ c ∈ range (min j (n-j)+1),
       ∑ b ∈ range (c+1), src n k j c b := by
  unfold U
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]
  refine Eq.trans (sum_subset (range_mono (show min j (n-j)+1 ≤ j+1 by omega)) ?_).symm ?_
  · intro c hc h
    rw [mem_range] at hc h
    rw [qzero (show n-j < c by omega)]
    ring
  apply sum_congr rfl
  intro c hc
  rw [mem_range] at hc
  simp only [src, ← mul_sum]
  rw [← block, Nat.sub_add_cancel (show c ≤ n+k-j by omega)]
  ring

theorem factor (r l b k : ℕ) (hl : l ≤ r) :
    qbinom (r+b+k) k * qbinom (r+b) (l+b) * qbinom (l+b) b =
      qbinom (r+k) k * qbinom r l * qbinom (r+k+b) b := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (poch_ne b) (poch_ne l))
       (mul_ne_zero (poch_ne (r-l)) (poch_ne k)))
  have ha := fac (r-l) (l+b)
  rw [show r-l+(l+b) = r+b by omega] at ha
  have hb := fac (r-l) l
  rw [Nat.sub_add_cancel hl] at hb
  calc
    _ = qbinom (r+b+k) k * qPoch k *
        (qbinom (r+b) (l+b) * (qbinom (l+b) b * qPoch b * qPoch l) * qPoch (r-l)) := by ring
    _ = qPoch (r+b+k) := by rw [fac, ha, fac]
    _ = qbinom (r+k+b) b * qPoch b *
        (qbinom (r+k) k * qPoch k * (qbinom r l * qPoch l * qPoch (r-l))) := by
      rw [hb, fac, fac, show r+k+b = r+b+k by omega]
    _ = _ := by ring

lemma tri_dbl (v : ℕ) : 2*tri v + v = v^2 := by
  induction v with
  | zero => rfl
  | succ v ih => rw [tri_step]; nlinarith

lemma degree (w l b u k : ℕ) :
    (w+l+b)^2+(k+k)*(w+l+b) + ((l+b)^2+(k+k)*(l+b)) + ((u+k+1)*b + tri b) =
    (tri (w+2*b+2*l+1)-l+2*k*(w+2*b+2*l)) + ((u+k)*b+tri b) + tri w := by
  have h := tri_dbl (w+2*b+2*l+1)
  have he : l ≤ tri (w+2*b+2*l+1) := by rw [tri_step]; omega
  apply Nat.eq_of_mul_eq_mul_left (show 0<2 by decide)
  have hw := tri_dbl w
  have hz := Nat.sub_add_cancel he
  generalize tri (w+2*b+2*l+1)-l = a at hz ⊢
  ring_nf at h hw hz ⊢
  omega

theorem join (n k j c b : ℕ) (hc : c ≤ j) (hm : c ≤ n-j) (hb : b ≤ c) (hj : j ≤ n) :
    src n k j c b =
    front k (n-j-b) (c-b) (n-(n-j-b)-(c-b)) *
      (H (n-j-b+k) (n-j-b+k-(c-b)) b *
       e (2*(n-j-b+k)+(n-(n-j-b)-(c-b))) ((n-(n-j-b)-(c-b))-2*b)) := by
  let r := n-j-b
  let l := c-b
  let w := j-c
  have hl : l ≤ r := by dsimp [l,r]; omega
  have s : n-(n-j-b)-(c-b) = w+2*b := by dsimp [w]; omega
  rw [s]
  unfold src front H e piece
  conv_lhs => rw [show n+k-j=r+b+k by dsimp [r]; omega, show n-j=r+b by dsimp [r]; omega,
      show 2*n+2*k-j-c=2*(n-j-b+k)+(w+2*b) by dsimp [w]; omega]
  rw [show w+2*b-2*b=w by omega]
  change X^(j^2+(k+k)*j) * qbinom (r+b+k) k * X^(c^2+(k+k)*c) *
    qbinom (2*(r+k)+(w+2*b)) w * qbinom (r+b) c *
      ((-1)^b * X^((r+b+k-c+1)*b+tri b) * qbinom c b) =
    X^(tri (w+2*b+2*l+1)-l+2*k*(w+2*b+2*l)) * qbinom (r+k) k * qbinom r l *
      ((-1)^b * X^((r+k-l)*b+tri b) * qbinom (r+k+b) b *
        (X^(tri w) * qbinom (2*(r+k)+(w+2*b)) w))
  rw [show r+b+k-c = (r-l)+k by dsimp [r,l]; omega,
      show r+k-l=(r-l)+k by omega, show c=l+b by dsimp [l]; omega,
      show j=w+l+b by dsimp [w,l]; omega]
  have h := degree w l b (r-l) k
  have p := congrArg (fun a : ℕ => (X:ℤ[X])^a) h
  rw [pow_add, pow_add, pow_add _ _ (tri w), pow_add _ _ ((r-l+k)*b+tri b)] at p
  calc
    _ = (-1)^b * qbinom (2*(r+k)+(w+2*b)) w *
       (qbinom (r+b+k) k * qbinom (r+b) (l+b) * qbinom (l+b) b) *
       (X^((w+l+b)^2+(k+k)*(w+l+b)) * X^((l+b)^2+(k+k)*(l+b)) *
        X^((r-l+k+1)*b+tri b)) := by ring
    _ = _ := by rw [factor _ _ _ _ hl,p]; ring

theorem decompose (n k : ℕ) :
    U n k k = ∑ r ∈ range (n+1), ∑ l ∈ range (min r (n-r)+1),
      front k r l (n-r-l) * packet (r+k) (r+k-l) (n-r-l) := by
  rw [expand]
  simp only [packet, mul_sum]
  simp_rw [sum_sigma']
  refine sum_bij' (fun ⟨j,c,b⟩ _ => ⟨n-j-b,c-b,b⟩)
    (fun ⟨r,l,b⟩ _ => ⟨n-r-b,l+b,b⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j,c,b⟩ h
    simp only [mem_sigma, mem_range] at h ⊢
    omega
  · rintro ⟨r,l,b⟩ h
    simp only [mem_sigma, mem_range] at h ⊢
    omega
  · rintro ⟨j,c,b⟩ h
    simp only [mem_sigma, mem_range] at h ⊢
    rw [show n-(n-j-b)-b=j by omega, show c-b+b=c by omega]
  · rintro ⟨r,l,b⟩ h
    simp only [mem_sigma, mem_range] at h ⊢
    rw [show n-(n-r-b)-b=r by omega, show l+b-b=l by omega]
  · rintro ⟨j,c,b⟩ h
    simp only [mem_sigma, mem_range] at h ⊢
    exact join n k j c b (by omega) (by omega) (by omega) (by omega)

def E (M : Finset ℕ) (u : ℕ) : ℤ[X] :=
  ∑ S ∈ powersetCard u M, X^(∑ i ∈ S, i)

@[simp] theorem E_zero (M : Finset ℕ) : E M 0 = 1 := by simp [E]

theorem E_insert {M : Finset ℕ} {i : ℕ} (hi : i ∉ M) (u : ℕ) :
    E (insert i M) (u+1) = E M (u+1) + X^i * E M u := by
  have hh (S : Finset ℕ) (hS : S ∈ powersetCard u M) : i ∉ S :=
    fun h => hi ((mem_powersetCard.mp hS).1 h)
  unfold E
  rw [powersetCard_succ_insert hi, sum_union, sum_image, mul_sum]
  · congr 1
    apply sum_congr rfl
    intro S hS
    rw [sum_insert (hh _ hS),pow_add]
  · intro S hS T hT eq
    have eq' := congrArg (fun s : Finset ℕ => s.erase i) eq
    simpa [hh _ hS,hh _ hT] using eq'
  · rw [disjoint_left]
    intro S hS hT
    obtain ⟨T,_,rfl⟩ := mem_image.mp hT
    exact hi ((mem_powersetCard.mp hS).1 (mem_insert_self _ _))

theorem E_range (n u : ℕ) : E (range n) u = e n u := by
  induction n generalizing u with
  | zero =>
    cases u with
    | zero => simp [e,tri,qbinom]
    | succ u =>
      have hz : powersetCard (u+1) (range 0) = ∅ := by
        rw [← not_nonempty_iff_eq_empty,powersetCard_nonempty]; simp
      unfold E
      rw [hz]; simp [e,qbinom]
  | succ n ih =>
    cases u with
    | zero => simp [e,tri,qbinom]
    | succ u =>
      rw [range_add_one, E_insert notMem_range_self, ih, ih]
      unfold e
      rw [tri_step, qbinom]
      by_cases h : u ≤ n
      · have hx : (X:ℤ[X])^n = X^u * X^(n-u) := by rw [← pow_add,Nat.add_sub_of_le h]
        rw [hx,pow_add]
        linear_combination (X:ℤ[X])^(tri u) * X^u * lower_ratio n u
      · simp [qzero (show n < u by omega),qzero (show n < u+1 by omega)]

theorem E_count (M : Finset ℕ) (u : ℕ) :
    ∑ i ∈ M, X^i * E (M.erase i) u = (↑(u+1) : ℤ[X]) * E M (u+1) := by
  unfold E
  simp only [mul_sum]
  have z (S : Finset ℕ) (hS : S ∈ powersetCard (u+1) M) :
      (↑(u+1) : ℤ[X]) * X^(∑ i ∈ S, i) = ∑ _i ∈ S, (X:ℤ[X])^(∑ i ∈ S, i) := by
    rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hS).2]
  rw [sum_congr rfl z]
  simp_rw [sum_sigma']
  refine sum_bij' (fun ⟨i,S⟩ _ => ⟨insert i S,i⟩)
    (fun ⟨S,i⟩ _ => ⟨i,S.erase i⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,S⟩ h
    simp only [mem_sigma,mem_powersetCard] at h ⊢
    obtain ⟨hi,hS,he⟩ := h
    exact ⟨⟨insert_subset hi (hS.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem (fun hp => notMem_erase i M (hS hp)),he]⟩,mem_insert_self _ _⟩
  · rintro ⟨S,i⟩ h
    simp only [mem_sigma,mem_powersetCard] at h ⊢
    exact ⟨h.1.1 h.2, erase_subset_erase _ h.1.1, by rw [card_erase_of_mem h.2,h.1.2]; omega⟩
  · rintro ⟨i,S⟩ h
    simp only [mem_sigma,mem_powersetCard] at h
    have hi : i ∉ S := fun hp => notMem_erase i M (h.2.1 hp)
    simp [hi]
  · rintro ⟨S,i⟩ h
    simp only [mem_sigma, mem_powersetCard] at h
    simp [insert_erase h.2]
  · rintro ⟨i,S⟩ h
    simp only [mem_sigma,mem_powersetCard] at h ⊢
    have hi : i ∉ S := fun hp => notMem_erase i M (h.2.1 hp)
    rw [sum_insert hi, pow_add]
def HasLog (R d : ℕ) (L : ℕ → ℤ[X]) : Prop :=
  (∀ t : ℕ, (↑(2*t) : ℤ[X]) * H R d t =
    ∑ j ∈ range t, L (j+1) * H R d (t-1-j)) ∧
  ∀ j : ℕ, 0 < j → ∀ i : ℕ, |(L j).coeff i| ≤ (j:ℤ)*6^j ∧
    ((L j).coeff i ≠ 0 → j*d ≤ i ∧ i ≤ j*(d+R+j))

def F (R d : ℕ) (M : Finset ℕ) (t : ℕ) : ℤ[X] :=
  ∑ b ∈ range (t/2+1), H R d b * E M (t-2*b)

def D (R d : ℕ) (M : Finset ℕ) : ℕ → ℤ[X]
  | 0 => 0
  | t+1 => ∑ i ∈ M, X^i * F R d (M.erase i) t

theorem F_range (R d s : ℕ) : F R d (range (2*R+s)) s = packet R d s := by
  simp only [F, E_range, packet]

@[simp] theorem F_zero (R d : ℕ) (M : Finset ℕ) : F R d M 0 = 1 := by
  simp [F, H, tri, qbinom]

theorem F_insert (R d : ℕ) {M : Finset ℕ} {i : ℕ} (hi : i ∉ M) (t : ℕ) :
    F R d (insert i M) (t+1) = F R d M (t+1) + X^i * F R d M t := by
  rw [← sub_eq_iff_eq_add', F,F,F,← sum_sub_distrib,mul_sum]
  symm
  let f (b : ℕ) := H R d b * E (insert i M) (t+1-2*b) - H R d b * E M (t+1-2*b)
  refine Eq.trans ?_ (sum_subset (range_mono (show t/2+1 ≤ (t+1)/2+1 by omega))
    (f := f) ?_)
  swap
  · intro b hb h'
    simp only [mem_range] at hb h'
    simp [f, show t+1-2*b=0 by omega]
  · apply sum_congr rfl
    intro b hb
    rw [mem_range] at hb
    unfold f
    rw [show t+1-2*b=t-2*b+1 by omega, E_insert hi]
    ring

theorem D_eval (R d : ℕ) (M : Finset ℕ) (t : ℕ) :
    D R d M t = ∑ b ∈ range (t/2+1),
        H R d b * ((↑(t-2*b) : ℤ[X]) * E M (t-2*b)) := by
  cases t with
  | zero => simp [D]
  | succ t =>
    rw [D]
    simp only [F,mul_sum]
    rw [sum_comm]
    let f (b : ℕ) := H R d b * ((↑(t+1-2*b) : ℤ[X]) * E M (t+1-2*b))
    refine Eq.trans ?_ (sum_subset (range_mono (show t/2+1 ≤ (t+1)/2+1 by omega))
      (f := f) ?_)
    swap
    · intro b hb h'
      simp only [mem_range] at hb h'
      simp [f, show t+1-2*b=0 by omega]
    · apply sum_congr rfl
      intro b hb
      rw [mem_range] at hb
      unfold f
      rw [show t+1-2*b=t-2*b+1 by omega, ← E_count, mul_sum]
      exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)

theorem deriv {R d : ℕ} {L : ℕ → ℤ[X]} (hl : HasLog R d L)
    (M : Finset ℕ) (t : ℕ) :
    (↑t : ℤ[X]) * F R d M t = D R d M t +
      ∑ j ∈ range (t/2), L (j+1) * F R d M (t-2*(j+1)) := by
  rw [D_eval,F,mul_sum, ← sub_eq_iff_eq_add', ← sum_sub_distrib]
  calc
    _ = ∑ b ∈ range (t/2+1), (↑(2*b) : ℤ[X]) * H R d b * E M (t-2*b) := by
      apply sum_congr rfl
      intro b hb
      rw [mem_range] at hb
      rw [Nat.cast_sub (show 2*b ≤ t by omega)]
      ring
    _ = _ := by
      simp only [hl.1, F, mul_sum, sum_mul]
      simp_rw [sum_sigma']
      refine sum_bij' (fun ⟨b,j⟩ _ => ⟨j,b-1-j⟩) (fun ⟨j,v⟩ _ => ⟨j+1+v,j⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨b,j⟩ h
        simp only [mem_sigma,mem_range] at h ⊢
        omega
      · rintro ⟨j,v⟩ h
        simp only [mem_sigma,mem_range] at h ⊢
        omega
      · rintro ⟨b,j⟩ h
        simp only [mem_sigma,mem_range] at h ⊢
        rw [show j+1+(b-1-j)=b by omega]
      · rintro ⟨j,v⟩ h
        simp only [mem_sigma,mem_range] at h ⊢
        rw [show j+1+v-1-j=v by omega]
      · rintro ⟨b,j⟩ h
        simp only [mem_sigma,mem_range] at h ⊢
        rw [show t-2*(j+1)-2*(b-1-j)=t-2*b by omega, mul_assoc]

def wt (p : ℤ[X]) (z : ℤ) := if 0 ≤ z then p.coeff z.toNat else 0

@[simp] theorem wt_nat (p : ℤ[X]) (u : ℕ) : wt p u = p.coeff u := by simp [wt]
@[simp] theorem wt_zero (z : ℤ) : wt 0 z = 0 := by simp [wt]

theorem wt_add (p q : ℤ[X]) (z : ℤ) : wt (p+q) z = wt p z + wt q z := by
  simp only [wt, coeff_add]; split <;> simp

theorem wt_scale (n : ℕ) (p : ℤ[X]) (z : ℤ) : wt (↑n * p) z = (n:ℤ)*wt p z := by
  rw [← C_eq_natCast]
  simp only [wt, coeff_C_mul]
  split <;> simp

theorem wt_sum (M : Finset ℕ) (p : ℕ → ℤ[X]) (z : ℤ) :
    wt (∑ i ∈ M, p i) z = ∑ i ∈ M, wt (p i) z := by
  simp only [wt, finsetSum_coeff]
  split <;> simp_all

theorem wt_shift (n : ℕ) (p : ℤ[X]) (z : ℤ) :
    wt (X^n*p) z = wt p (z-n) := by
  by_cases hz : 0 ≤ z
  · lift z to ℕ using hz
    rw [wt_nat]
    by_cases h : n ≤ z
    · rw [← Nat.cast_sub h, wt_nat, ← coeff_X_pow_mul p n (z-n), Nat.sub_add_cancel h]
    · simp [wt, coeff_X_pow_mul', h]
  · simp [wt, hz, show ¬(n:ℤ) ≤ z by omega]

theorem wt_mul (p q : ℤ[X]) (z : ℤ) (M : Finset ℕ)
    (hp : ∀ i, p.coeff i ≠ 0 → i ∈ M) :
    wt (p*q) z = ∑ i ∈ M, p.coeff i * wt q (z-i) := by
  have he : p = ∑ i ∈ M, C (p.coeff i) * X^i := by
    refine p.as_sum_support_C_mul_X_pow.trans ?_
    apply sum_subset (show p.support ⊆ M from fun i hi => hp i (mem_support_iff.mp hi))
    intro i _ hi
    simp [notMem_support_iff.mp hi]
  conv_lhs => rw [he, sum_mul, wt_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc, ← wt_shift]
  simp only [wt, coeff_C_mul]
  split <;> simp

def band (s R d j : ℕ) := Icc (j*d-6*s) (j*(d+R+s)+6*s)

theorem weightPairs (s R d j : ℕ) (hd : 6*s ≤ d) (hj : 0 < j) (f : ℕ → ℤ)
    (hf : ∀ i, 0 ≤ f i) :
    ((6*s:ℕ):ℤ) * (∑ u ∈ band s R d (j+1), f u) ≤
      ∑ w ∈ band s R d j, ∑ v ∈ band s R d 1, f (w+v) := by
  let left (u : ℕ) := max (d-6*s) (u-(j*(d+R+s)+6*s))
  let p (x : ℕ × ℕ) := (x.1-(left x.1+x.2),left x.1+x.2)
  let A := band s R d (j+1) ×ˢ range (6*s)
  let B := band s R d j ×ˢ band s R d 1
  have hh : d ≤ j*d := Nat.le_mul_of_pos_left d hj
  have hl : j*d ≤ j*(d+R+s) := Nat.mul_le_mul_left j (by omega)
  have he (x : ℕ × ℕ) (hx : x ∈ A) :
      p x ∈ B ∧ (p x).1+(p x).2=x.1 := by
    simp only [A,B,mem_product,band,mem_Icc,mem_range,p,left,add_mul,one_mul] at hx ⊢
    omega
  have hs : A.image p ⊆ B := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (he _ hy).1
  have hi : Set.InjOn p A := by
    intro x hx y hy e
    have h₁ : x.1=y.1 := by rw [← (he _ hx).2,e,(he _ hy).2]
    have h₂ : left x.1+x.2=left y.1+y.2 := congrArg Prod.snd e
    rw [h₁] at h₂
    exact Prod.ext h₁ (Nat.add_left_cancel h₂)
  calc
    _ = ∑ x ∈ A, f x.1 := by
      simp only [A,sum_product,sum_const,card_range,nsmul_eq_mul,mul_sum]
    _ = ∑ x ∈ A.image p, f (x.1+x.2) := by
      rw [sum_image hi]
      exact sum_congr rfl fun x hx => by rw [(he _ hx).2]
    _ ≤ ∑ x ∈ B, f (x.1+x.2) := sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hf _)
    _ = _ := sum_product _ _ _

def arena (s R : ℕ) (M : Finset ℕ) (t : ℕ) : Prop :=
  M ⊆ range (2*R+s) ∧ (range (2*R+s) \ M).card + t ≤ s

theorem arena.down {s R t : ℕ} {M : Finset ℕ} (hm : arena s R M t)
    {u : ℕ} (hu : u ≤ t) : arena s R M u :=
  ⟨hm.1,(Nat.add_le_add_left hu _).trans hm.2⟩

theorem arena.erase {s R t : ℕ} {M : Finset ℕ} (hm : arena s R M t)
    (i : ℕ) {u : ℕ} (hu : u < t) : arena s R (M.erase i) u := by
  refine ⟨(erase_subset i M).trans hm.1, ?_⟩
  have he : range (2*R+s) \ M.erase i ⊆ insert i (range (2*R+s) \ M) := by
    intro x h
    simp only [mem_sdiff,mem_erase,mem_insert] at h ⊢
    by_cases hxi : x = i <;> simp_all
  have hc := (card_le_card he).trans (card_insert_le _ _)
  have := hm.2
  omega

def pool (M : Finset ℕ) (v : ℕ) :=
  M.filter fun i => i ≤ v ∧ v-i ∈ M.erase i

theorem pool_card {s R d v t : ℕ} {M : Finset ℕ}
    (hs : 0 < s) (hd : 32*s ≤ d) (hr : d ≤ R) (hm : arena s R M t) (hv : v ∈ band s R d 1) :
    22*s+4*t ≤ (pool M v).card := by
  simp only [band,mem_Icc,one_mul] at hv
  let B := range (2*R+s) \ M
  have he : Icc (v+1-(2*R+s)) (min v (2*R+s-1)) ⊆
      (pool M v ∪ (B ∪ B.image (fun i => v-i))) ∪ {v/2} := by
    intro i hi
    rw [mem_Icc] at hi
    simp only [mem_union,mem_singleton]
    by_cases h : i ∈ M
    · by_cases g : v-i ∈ M
      · by_cases a : v-i = i
        · exact Or.inr (by omega)
        · exact Or.inl (Or.inl (mem_filter.mpr ⟨h,by omega,mem_erase.mpr ⟨a,g⟩⟩))
      · refine Or.inl (Or.inr (Or.inr (mem_image.mpr ⟨v-i, ?_, by omega⟩)))
        exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),g⟩
    · exact Or.inl (Or.inr (Or.inl (mem_sdiff.mpr ⟨mem_range.mpr (by omega),h⟩)))
  have hb : B.card + t ≤ s := hm.2
  have ha := (card_le_card he).trans (card_union_le _ _)
  have h₁ := card_union_le (pool M v) (B ∪ B.image (fun i => v-i))
  have h₂ := card_union_le B (B.image (fun i => v-i))
  have h₃ : (B.image (fun i => v-i)).card ≤ B.card := card_image_le
  rw [Nat.card_Icc,card_singleton] at ha
  omega

def Good (R d : ℕ) (M : Finset ℕ) (t : ℕ) : Prop :=
  ∀ z : ℤ, 0 ≤ wt (F R d M t) z ∧ wt (D R d M t) z ≤ 2*t*wt (F R d M t) z

def Earlier (s R d t : ℕ) : Prop :=
  ∀ (v : ℕ), v < t → ∀ M, arena s R M v → Good R d M v

def loss (R d : ℕ) (M : Finset ℕ) (t : ℕ) (z : ℤ) (i : ℕ) : ℤ :=
  if t=0 then 0 else wt (F R d (M.erase i) (t-1)) (z-i)

theorem loss_total (R d : ℕ) (M : Finset ℕ) (t : ℕ) (z : ℤ) :
    ∑ i ∈ M, loss R d M t z i = wt (D R d M t) z := by
  cases t with
  | zero => simp [D,loss]
  | succ t => simp only [D,wt_sum,wt_shift,loss,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]

theorem erase_eq {i : ℕ} {M : Finset ℕ} (hi : i ∈ M) (R d t : ℕ) (z : ℤ) :
    wt (F R d M t) z = wt (F R d (M.erase i) t) z + loss R d M t z i := by
  cases t with
  | zero => simp [loss]
  | succ t =>
    have he := F_insert R d (notMem_erase i M) t
    rw [insert_erase hi] at he
    rw [he,wt_add,wt_shift]
    simp [loss]

theorem Earlier.loss_nn {s R d t u : ℕ} {M : Finset ℕ} (ih : Earlier s R d t)
    (hu : u ≤ t) (hm : arena s R M u) (z : ℤ) (i : ℕ) :
    0 ≤ loss R d M u z i := by
  cases u with
  | zero => simp [loss]
  | succ v =>
    simp only [loss,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    exact (ih v (by omega) _ (hm.erase i (by omega)) _).1

theorem restore {s R d u i j : ℕ} {M : Finset ℕ}
    (ih : Earlier s R d (u+2)) (hm : arena s R M (u+2))
    (hi : i ∈ M) (hj : j ∈ M.erase i) (z : ℤ) :
    wt (F R d M u) z ≤ wt (F R d ((M.erase i).erase j) u) z +
      loss R d M u z i + loss R d M u z j := by
  rw [erase_eq hi,erase_eq hj]
  have he : loss R d (M.erase i) u z j ≤ loss R d M u z j := by
    cases u with
    | zero => simp [loss]
    | succ v =>
      simp only [loss,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      have h := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩
      rw [erase_right_comm,erase_eq h]
      exact le_add_of_nonneg_right (ih.loss_nn (by omega) (hm.erase j (by omega)) _ _)
  omega

theorem pool_sum {s R d u v : ℕ} {M : Finset ℕ}
    (hd : 32*s ≤ d) (hr : d ≤ R) (ih : Earlier s R d (u+2))
    (hm : arena s R M (u+2)) (hv : v ∈ band s R d 1) (z : ℤ) :
    22*(s:ℤ)*wt (F R d M u) z ≤
      ∑ i ∈ pool M v, wt (F R d ((M.erase i).erase (v-i)) u) z := by
  let f := loss R d M u z
  have ht := hm.2
  have ha (i : ℕ) (hi : i ∈ pool M v) : i ≤ v ∧ v-i ∈ M.erase i :=
    (mem_filter.mp hi).2
  have hn := ih.loss_nn (show u ≤ u+2 by omega) (hm.down (by omega)) z
  have h₁ : ∑ i ∈ pool M v, f i ≤ wt (D R d M u) z := by
    rw [← loss_total]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ M) (fun i _ _ => hn i)
  have h₂ : ∑ i ∈ pool M v, f (v-i) ≤ wt (D R d M u) z := by
    rw [← loss_total, ← sum_image]
    · apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hn i)
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (mem_erase.mp (ha _ hj).2).2
    · intro i hi j hj eq
      have := (ha i hi).1
      have := (ha j hj).1
      change v-i=v-j at eq
      omega
  have h₃ : (∑ _i ∈ pool M v, wt (F R d M u) z) ≤
      ∑ i ∈ pool M v, (wt (F R d ((M.erase i).erase (v-i)) u) z + f i + f (v-i)) :=
    sum_le_sum fun i hi => restore ih hm (mem_filter.mp hi).1 (ha i hi).2 z
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib] at h₃
  obtain ⟨hx,hy⟩ := ih u (by omega) M (hm.down (by omega)) z
  have hb : (22:ℤ)*s+4*((u+2:ℕ):ℤ) ≤ (pool M v).card := by
    exact_mod_cast pool_card (by omega) hd hr hm hv
  have hw := mul_le_mul_of_nonneg_right hb hx
  push_cast at hw
  linarith only [h₁,h₂,h₃,hy,hw,hx]

theorem pool_total {s R d u : ℕ} {M : Finset ℕ}
    (ih : Earlier s R d (u+2)) (hm : arena s R M (u+2)) (z : ℤ) :
    (∑ v ∈ band s R d 1, ∑ i ∈ pool M v,
      wt (F R d ((M.erase i).erase (v-i)) u) (z-v)) ≤
    2*((u:ℤ)+1)*wt (D R d M (u+2)) z := by
  let A := (band s R d 1).sigma (pool M)
  let B := M.sigma (fun i => M.erase i)
  let p : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.2, x.1-x.2⟩
  let g : (Σ _ : ℕ, ℕ) → ℤ :=
    fun x => wt (F R d ((M.erase x.1).erase x.2) u) (z-x.1-x.2)
  have ht (x : Σ _ : ℕ, ℕ) (hx : x ∈ A) : x.2 ≤ x.1 ∧ p x ∈ B := by
    simp only [A,mem_sigma,pool,mem_filter] at hx
    exact ⟨hx.2.2.1,mem_sigma.mpr ⟨hx.2.1,hx.2.2.2⟩⟩
  have hi : Set.InjOn p A := by
    rintro ⟨a,b⟩ hx ⟨c,e⟩ hy eq
    have h₁ : b ≤ a := (ht _ hx).1
    have h₂ : e ≤ c := (ht _ hy).1
    have hb : b=e := congrArg Sigma.fst eq
    have hc : a-b=c-e := congrArg (fun x : Σ _ : ℕ, ℕ => x.snd) eq
    rw [hb, show a=c by omega]
  have hs : A.image p ⊆ B := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (ht _ hy).2
  calc
    _ = ∑ x ∈ A.image p, g x := by
      rw [sum_image hi,sum_sigma']
      refine sum_congr rfl ?_
      intro x hx
      have h := (ht _ hx).1
      simp only [g,p, Nat.cast_sub h]
      rw [show z - (x.2:ℤ) - ((x.1:ℤ)-x.2) = z-x.1 by ring]
    _ ≤ ∑ x ∈ B, g x := by
      apply sum_le_sum_of_subset_of_nonneg hs
      exact fun x _ _ => (ih u (by omega) _ ((hm.erase x.1 (u := u+1) (by omega)).erase x.2 (by omega)) _).1
    _ ≤ _ := by
      unfold B g
      rw [sum_sigma, D,wt_sum,mul_sum]
      apply sum_le_sum
      intro i hi
      have h := (ih (u+1) (by omega) _ (hm.erase i (by omega)) (z-i)).2
      simp only [D,wt_sum,wt_shift,Nat.cast_add,Nat.cast_one] at h ⊢
      exact h

def mass (s R d : ℕ) (M : Finset ℕ) (t : ℕ) (z : ℤ) (j : ℕ) :=
  ∑ v ∈ band s R d j, wt (F R d M (t-2*j)) (z-v)

theorem gain {s R d u : ℕ} {M : Finset ℕ}
    (hd : 32*s ≤ d) (hr : d ≤ R) (ih : Earlier s R d (u+2))
    (hm : arena s R M (u+2)) (z : ℤ) :
    11 * (∑ v ∈ band s R d 1, wt (F R d M u) (z-v)) ≤ wt (D R d M (u+2)) z := by
  let f := ∑ v ∈ band s R d 1, wt (F R d M u) (z-v)
  have ht := hm.2
  have hn : 0 ≤ f := sum_nonneg fun v _ => (ih u (by omega) M (hm.down (by omega)) _).1
  have h : 22*(s:ℤ)*f ≤ 2*((u:ℤ)+1)*wt (D R d M (u+2)) z := by
    unfold f
    rw [mul_sum]
    exact le_trans (sum_le_sum (fun v hv => pool_sum hd hr ih hm hv (z-v))) (pool_total ih hm z)
  have hs : (u:ℤ)+1 ≤ s := by omega
  change 11*f ≤ _
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < 2*(u+1:ℤ) by omega)
  linarith only [h,mul_le_mul_of_nonneg_right hs hn]

theorem mass_step {s R d t j : ℕ} {M : Finset ℕ}
    (hd : 32*s ≤ d) (hr : d ≤ R) (ih : Earlier s R d t)
    (hm : arena s R M t) (hj : 0 < j) (ht : 2*(j+1) ≤ t) (z : ℤ) :
    33 * mass s R d M t z (j+1) ≤ mass s R d M t z j := by
  let u := t-2*(j+1)
  have hu : u+2 < t := by dsimp [u]; omega
  have ht' := hm.2
  have hs : (0:ℤ)<s := by omega
  let f := fun v : ℕ => wt (F R d M u) (z-v)
  have hf (i : ℕ) : 0 ≤ f i := (ih u (by omega) M (hm.down (by omega)) _).1
  have hh : Earlier s R d (u+2) :=
    fun v hv A ha => ih v (lt_trans hv hu) A ha
  have he : t-2*j=u+2 := by dsimp [u]; omega
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<2*s by omega)
  calc
    _ = 11*(((6*s:ℕ):ℤ) * ∑ v ∈ band s R d (j+1), f v) := by
      change 2*(s:ℤ)*(33*mass s R d M t z (j+1)) = 11*(((6*s:ℕ):ℤ)*mass s R d M t z (j+1))
      push_cast
      ring
    _ ≤ 11*∑ w ∈ band s R d j, ∑ v ∈ band s R d 1, f (w+v) :=
      mul_le_mul_of_nonneg_left (weightPairs s R d j (by omega) hj f hf) (by decide)
    _ ≤ _ := by
      rw [mul_sum, mass, he, mul_sum]
      apply sum_le_sum
      intro w hw
      have h := gain hd hr hh (hm.down hu.le) (z-w)
      simp only [f, Nat.cast_add,← sub_sub]
      refine h.trans ?_
      obtain ⟨hp,hq⟩ := ih (u+2) hu M (hm.down hu.le) (z-w)
      exact hq.trans (mul_le_mul_of_nonneg_right (by omega) hp)

def budget (j : ℕ) : ℤ := if j=1 then 2 else j*6^j

theorem single (R i : ℕ) : (qbinom (R+1) 1).coeff i = if i ≤ R then 1 else 0 := by
  induction R generalizing i with
  | zero =>
    rw [OMA.R_mo_85863_R2.Previous.diag,coeff_one]
    split_ifs <;> omega
  | succ R ih =>
    rw [qbinom, qbinom, coeff_add, coeff_one, coeff_X_pow_mul', ih]
    split_ifs <;> omega

theorem budget_cap {R d j : ℕ} {L : ℕ → ℤ[X]} (hl : HasLog R d L)
    (hj : 0 < j) (i : ℕ) : |(L j).coeff i| ≤ budget j := by
  by_cases he : j = 1
  · subst j
    have h := hl.1 1
    have hz : H R d 0 = 1 := by simp [H,tri,qbinom]
    have hu : H R d 1 = -(X^d * qbinom (R+1) 1) := by simp [H,tri]
    rw [hu, sum_range_one,show 1-1-0=0 by rfl,hz,mul_one,mul_one] at h
    change (↑(2:ℕ) : ℤ[X]) * -(X^d * qbinom (R+1) 1) = L 1 at h
    rw [← h, ← C_eq_natCast, coeff_C_mul, coeff_neg, coeff_X_pow_mul',single]
    simp only [budget,if_true]
    split_ifs <;> norm_num
  · rw [budget, if_neg he]
    exact (hl.2 j hj i).1

theorem power_sum (v : ℕ → ℤ) (m : ℕ) (hm : 0 < m)
    (hv : ∀ i, 0 < i → i ≤ m → 0 ≤ v i)
    (hs : ∀ i, 0 < i → i+1 ≤ m → 33*v (i+1) ≤ v i) :
    (∑ i ∈ range m, budget (i+1)*v (i+1)) ≤ 5*v 1 := by
  have hb (a : ℕ) (ha : a+2 ≤ m) :
      8*(∑ i ∈ range (a+2), budget (i+1)*v (i+1)) +
        3*(budget (a+2)*v (a+2)) ≤ 8*(5*v 1) := by
    induction a with
    | zero =>
      norm_num [sum_range_succ, budget]
      linarith only [hs 1 (by omega) ha]
    | succ a ih =>
      have hn : budget (a+2+1) ≤ 9 * budget (a+2) := by
        rw [budget, if_neg (by omega), budget, if_neg (by omega), pow_succ]
        push_cast
        nlinarith [show 0 ≤ (a:ℤ)*6^(a+2) by positivity]
      have hp : 0 ≤ budget (a+2) := by unfold budget; split <;> positivity
      have h := mul_le_mul_of_nonneg_left (hs (a+2) (by omega) ha) hp
      have h' := mul_le_mul_of_nonneg_right hn (hv (a+2+1) (by omega) ha)
      rw [sum_range_succ]
      linarith only [ih (by omega), h,h']
  match m with
  | 0 => omega
  | 1 => simp [budget]; linarith [hv 1 (by omega) (by omega)]
  | a+2 =>
    have hp : 0 ≤ budget (a+2) := by unfold budget; split <;> positivity
    linarith only [hb a le_rfl,mul_nonneg hp (hv (a+2) (by omega) le_rfl)]
theorem log_cost {s R d t j : ℕ} {M : Finset ℕ} {L : ℕ → ℤ[X]} (hl : HasLog R d L)
    (ih : Earlier s R d t) (hm : arena s R M t)
    (hj : 0 < j) (ht : 2*j ≤ t) (z : ℤ) :
    -wt (L j * F R d M (t-2*j)) z ≤ budget j * mass s R d M t z j := by
  have h := hm.2
  have ha (i : ℕ) (hi : (L j).coeff i ≠ 0) : i ∈ band s R d j := by
    obtain ⟨hl',hu⟩ := (hl.2 j hj i).2 hi
    have hz : j*(d+R+j) ≤ j*(d+R+s) := Nat.mul_le_mul_left j (by omega)
    rw [band,mem_Icc]
    omega
  rw [wt_mul _ _ _ _ ha, ← sum_neg_distrib, mass,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← neg_mul]
  exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (budget_cap hl hj i))
    (ih (t-2*j) (by omega) _ (hm.down (by omega)) _).1

theorem positive {s R d : ℕ} {L : ℕ → ℤ[X]} (hl : HasLog R d L)
    (hd : 32*s ≤ d) (hr : d ≤ R) (t : ℕ) (M : Finset ℕ) (hm : arena s R M t) :
    Good R d M t := by
  induction t using Nat.strong_induction_on generalizing M with
  | h t ih =>
    change Earlier s R d t at ih
    intro z
    have eq := congrArg (fun p => wt p z) (deriv hl M t)
    simp only [wt_scale,wt_add,wt_sum] at eq
    have hD : 0 ≤ wt (D R d M t) z := by
      rw [← loss_total]
      exact sum_nonneg fun i _ => ih.loss_nn le_rfl hm z i
    match t with
    | 0 =>
      rw [F_zero, D, wt_zero]
      simp only [wt,coeff_one,Nat.cast_zero,mul_zero]
      split_ifs <;> omega
    | 1 =>
      simp only [Nat.cast_one,one_mul,show 1/2 = (0:ℕ) by decide,range_zero,
        sum_empty,add_zero] at eq
      rw [eq]
      norm_num
      omega
    | u+2 =>
      let t := u+2
      have hM : 11 * mass s R d M t z 1 ≤ wt (D R d M t) z := by
        simpa [t,mass] using gain hd hr ih hm z
      have hcost :
          -(∑ i ∈ range (t/2), wt (L (i+1) * F R d M (t-2*(i+1))) z) ≤
          5 * mass s R d M t z 1 := by
        rw [← sum_neg_distrib]
        refine le_trans (b := ∑ i ∈ range (t/2), budget (i+1) * mass s R d M t z (i+1))
          (sum_le_sum ?_) (power_sum (mass s R d M t z) (t/2) (by unfold t; omega) ?_ ?_)
        · intro i hi
          rw [mem_range] at hi
          exact log_cost hl ih hm (by omega) (by unfold t at *; omega) z
        · intro i hi hu
          unfold mass
          apply sum_nonneg
          intro v _
          exact (ih (t-2*i) (by unfold t; omega) M (hm.down (by unfold t; omega)) _).1
        · intro i hi ht
          exact mass_step hd hr ih hm hi (by unfold t at *; omega) z
      unfold t at hM hcost
      have hb : wt (D R d M (u+2)) z ≤ 2*((u+2:ℕ):ℤ)*wt (F R d M (u+2)) z := by
        linarith only [eq,hM,hcost,hD]
      exact ⟨nonneg_of_mul_nonneg_right (hD.trans hb) (by positivity), hb⟩
namespace LogEst
section

abbrev P := ℤ[X]

private theorem triangular (a b : ℕ → ℚ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range (i+1), a j * b (i-j)) ≤
      (∑ i ∈ range n, a i) * (∑ i ∈ range n, b i) := by
  rw [sum_mul_sum, sum_sigma' (range n) (fun i => range (i+1))
    (fun i j => a j * b (i-j)), ← sum_product']
  let r := ((range n) ×ˢ (range n)).filter fun x => x.1+x.2 < n
  refine le_trans (b := ∑ x ∈ r, a x.1 * b x.2) ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) fun p _ _ => mul_nonneg (ha _) (hb _))
  apply le_of_eq
  apply sum_bij' (fun x _ => (x.2, x.1-x.2)) (fun p _ => ⟨p.1+p.2, p.1⟩)
  · rintro ⟨i,j⟩ h
    simp at h
    change (⟨j + (i-j),j⟩ : Σ _ : ℕ, ℕ) = ⟨i,j⟩
    rw [Nat.add_sub_of_le (by omega : j ≤ i)]
  · rintro ⟨i,j⟩ h
    simp
  · intro x _
    rfl
  · intro x hx
    simp [r] at hx ⊢
    omega
  · intro p hp
    simp [r] at hp ⊢
    exact hp.2

def mass (p : P) : ℚ := ∑ i ∈ p.support, |(p.coeff i : ℚ)|

theorem mass_nn (p : P) : 0 ≤ mass p := sum_nonneg fun _ _ => abs_nonneg _

theorem mass_cap (p : P) (s : Finset ℕ) :
    (∑ i ∈ s, |(p.coeff i : ℚ)|) ≤ mass p := by
  have he : (∑ i ∈ s, |(p.coeff i : ℚ)|) =
      ∑ i ∈ s ∩ p.support, |(p.coeff i : ℚ)| := by
    symm
    apply sum_subset inter_subset_left
    intro i hi h
    have hh : p.coeff i = 0 := by simpa [hi, mem_support_iff] using h
    simp [hh]
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => abs_nonneg _

theorem mass_add (p q : P) : mass (p+q) ≤ mass p + mass q := by
  unfold mass
  refine le_trans ?_ (add_le_add (mass_cap p (p+q).support) (mass_cap q (p+q).support))
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add, Int.cast_add]; exact abs_add_le _ _

theorem mass_sub (p q : P) : mass (p-q) ≤ mass p + mass q := by
  have h : mass (-q) = mass q := by simp [mass]
  rw [sub_eq_add_neg]
  exact (mass_add _ _).trans (by rw [h])

theorem mass_sum (s : Finset ℕ) (g : ℕ → P) :
    mass (∑ i ∈ s, g i) ≤ ∑ i ∈ s, mass (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (mass_add _ _).trans (add_le_add le_rfl ih)

theorem mass_mul (p q : P) : mass (p*q) ≤ mass p * mass q := by
  let N := (p*q).natDegree+1
  let a := fun i => |(p.coeff i : ℚ)|
  let b := fun i => |(q.coeff i : ℚ)|
  have sub : (p*q).support ⊆ range N := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero (mem_support_iff.mp hi)))
  refine le_trans ?_ (mul_le_mul (mass_cap p (range N)) (mass_cap q (range N))
    (sum_nonneg fun _ _ => abs_nonneg _) (mass_nn _))
  refine le_trans ?_ (triangular a b (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) N)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)).trans ?_
  apply sum_le_sum
  intro i _
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => p.coeff j * q.coeff k), Int.cast_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
    simp [Int.cast_mul, abs_mul, a, b])

theorem mass_shift (n : ℕ) (p : P) : mass (X^n*p) ≤ mass p := by
  have h : mass (X^n) = 1 := by simp [mass]
  exact (mass_mul _ _).trans (by rw [h, one_mul])

theorem mass_nat (n : ℕ) (p : P) : mass ((↑n : P)*p) ≤ n * mass p := by
  have h : mass (↑n) = n := by
    by_cases h : n = 0
    · simp [h, mass]
    · rw [show (↑n : P) = C (n : ℤ) by simp]
      rw [mass, support_C (by exact_mod_cast h)]
      simp
  exact (mass_mul _ _).trans (by rw [h])

theorem mass_half (p : P) (j : ℕ) (hj : 0 < j) (i : ℕ) :
    2 * |(p.coeff i : ℚ)| ≤ mass (X^j * p - p) := by
  let g := X^j*p-p
  have hh : |(p.coeff i : ℚ)| ≤ ∑ l ∈ range (i+1), |(g.coeff l : ℚ)| := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rw [sum_range_succ]
      have hx : (p.coeff i : ℚ) = ((X^j*p).coeff i : ℚ) - g.coeff i := by
        simp [g, coeff_sub]
      rw [hx]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [coeff_X_pow_mul']
      split
      · exact (ih (i-j) (by omega)).trans (sum_le_sum_of_subset_of_nonneg
          (range_mono (by omega)) fun _ _ _ => abs_nonneg _)
      · simp only [Int.cast_zero, abs_zero]
        exact sum_nonneg fun _ _ => abs_nonneg _
  have right (t k : ℕ) (h : p.natDegree < k+t) :
      (∑ l ∈ range (k+1), |(g.coeff l : ℚ)|) + |(p.coeff k : ℚ)| ≤ mass g := by
    induction t generalizing k with
    | zero =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k), Int.cast_zero, abs_zero, add_zero]
      exact mass_cap g _
    | succ t ih =>
      have he : (p.coeff k : ℚ) = (g.coeff (k+j) : ℚ) + (p.coeff (k+j) : ℚ) := by
        rw [show g = X^j*p-p by rfl, coeff_sub, coeff_X_pow_mul, Int.cast_sub, sub_add_cancel]
      have hsum : (∑ l ∈ range (k+1), |(g.coeff l : ℚ)|) ≤
          ∑ l ∈ range (k+j), |(g.coeff l : ℚ)| :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => abs_nonneg _
      rw [he]
      refine le_trans (add_le_add hsum (abs_add_le _ _)) ?_
      rw [← add_assoc, ← sum_range_succ]
      exact ih (k+j) (by omega)
  rw [two_mul]
  exact (add_le_add hh le_rfl).trans (right (p.natDegree+1) i (by omega))

private theorem scaled (b : ℕ → ℚ) (hb : ∀ i, 0 ≤ b i) (h0 : b 0 = 1)
    (step : ∀ n : ℕ, b (n+1) ≤ b n + ∑ j ∈ range (n+1), b j * b (n-j)) :
    ∀ n : ℕ, (∑ i ∈ range (n+1), b i / 6^i) ≤ 2 := by
  let a := fun i => b i / 6^i
  have ha (i : ℕ) : 0 ≤ a i := div_nonneg (hb i) (by positivity)
  have st (i : ℕ) : 6 * a (i+1) ≤ a i + ∑ j ∈ range (i+1), a j * a (i-j) := by
    calc
      _ = b (i+1) / 6^i := by dsimp [a]; rw [pow_succ]; field_simp
      _ ≤ (b i + ∑ j ∈ range (i+1), b j * b (i-j)) / 6^i :=
        div_le_div_of_nonneg_right (step i) (by positivity)
      _ = _ := by
        rw [add_div, sum_div]
        congr 1
        apply sum_congr rfl
        intro j hj
        have hji := mem_range.mp hj
        dsimp [a]
        rw [div_mul_div_comm, ← pow_add, Nat.add_sub_of_le (by omega : j ≤ i)]
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    change (∑ i ∈ range (n+1+1), a i) ≤ 2
    change (∑ i ∈ range (n+1), a i) ≤ 2 at ih
    rw [sum_range_succ']
    have h := sum_le_sum (s := range (n+1)) fun i _ => st i
    rw [← mul_sum, sum_add_distrib] at h
    have hh := (triangular a a ha ha (n+1)).trans
      (mul_le_mul ih ih (sum_nonneg fun i _ => ha i) (by norm_num))
    have z : a 0 = 1 := by simp [a, h0]
    linarith

abbrev S := PowerSeries P

def tau : S →+* S := PowerSeries.rescale (Polynomial.X : P)
def phi (R d : ℕ) : S := PowerSeries.mk (H R d)
def inv (R d : ℕ) : S := (phi R d).invOfUnit 1
def beta (R d : ℕ) : S := tau (phi R d) * inv R d
def gam (R d : ℕ) : S :=
  1 + (PowerSeries.X : S) * ((PowerSeries.C : P →+* S) ((Polynomial.X : P)^(d+R+1)) * tau (beta R d) - (PowerSeries.C : P →+* S) ((Polynomial.X : P)^d))
def E (f : S) : S := (PowerSeries.X : S) * (PowerSeries.derivative P f + PowerSeries.derivative P f)
def lam (R d : ℕ) : S := E (phi R d) * inv R d

variable (R d : ℕ)

theorem cf_tau (f : S) (n : ℕ) : (fun i => (PowerSeries.coeff (R := P) i)) n (tau f) = (Polynomial.X : P)^n * (fun i => (PowerSeries.coeff (R := P) i)) n f :=
  PowerSeries.coeff_rescale _ _ _

@[simp] theorem cf_phi (n : ℕ) : (fun i => (PowerSeries.coeff (R := P) i)) n (phi R d) = H R d n :=
  PowerSeries.coeff_mk _ _

@[simp] theorem hz : H R d 0 = 1 := by simp [H, tri, qbinom]

theorem inv_ok : phi R d * inv R d = 1 := by
  apply PowerSeries.mul_invOfUnit
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  exact (cf_phi _ _ _).trans (hz _ _)

theorem beta_ok : beta R d * phi R d = tau (phi R d) := by
  unfold beta
  rw [mul_assoc, mul_comm (inv _ _), inv_ok, mul_one]

theorem lam_ok : lam R d * phi R d = E (phi R d) := by
  unfold lam
  rw [mul_assoc, mul_comm (inv _ _), inv_ok, mul_one]

theorem e_cf (f : S) (n : ℕ) : (fun i => (PowerSeries.coeff (R := P) i)) n (E f) = ((2*n : ℕ) : P) * (fun i => (PowerSeries.coeff (R := P) i)) n f := by
  cases n with
  | zero => simp [E, PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [E, PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_derivative]
    push_cast
    ring

theorem e_tau (f : S) : E (tau f) = tau (E f) := by
  apply PowerSeries.ext
  intro n
  rw [e_cf, cf_tau, cf_tau, e_cf]
  ring

private theorem ps_prod (A : Type) [CommRing A] (f g : PowerSeries A) :
    PowerSeries.derivative A (f*g) =
      f*PowerSeries.derivative A g + g*PowerSeries.derivative A f :=
  (PowerSeries.derivative A).leibniz f g

theorem e_prod (f g : S) : E (f*g) = E f*g + E g*f := by
  unfold E
  rw [ps_prod]
  ring

theorem h_ratio (n : ℕ) :
    (1-(Polynomial.X : P)^(n+1)) * qbinom (R+(n+1)) (n+1) =
      (1-(Polynomial.X : P)^(R+n+1)) * qbinom (R+n) n := by
  apply mul_right_cancel₀ (mul_ne_zero (poch_ne n) (poch_ne R))
  calc
    _ = qbinom (R+(n+1)) (n+1) * qPoch (n+1) * qPoch R := by rw [poch_end]; ring
    _ = _ := by
      rw [fac, ← Nat.add_assoc, poch_end, ← fac R n]
      ring

theorem h_step (n : ℕ) :
    H R d (n+1) - (Polynomial.X : P)^(n+1)*H R d (n+1) =
    (Polynomial.X : P)^(d+R+1) * ((Polynomial.X : P)^n * ((Polynomial.X : P)^n * H R d n)) - (Polynomial.X : P)^d * ((Polynomial.X : P)^n * H R d n) := by
  have hh := h_ratio R n
  unfold H
  rw [tri_step, pow_succ (-1 : P),
    show d*(n+1)+(tri n+n) = d + n + (d*n+tri n) by ring, pow_add (Polynomial.X : P) (d+n),
    pow_add (Polynomial.X : P) d n, pow_succ (Polynomial.X : P) (d+R), pow_add (Polynomial.X : P) d R]
  rw [pow_succ (Polynomial.X : P) (R+n), pow_add (Polynomial.X : P) R n] at hh
  rw [pow_succ (Polynomial.X : P) n] at *
  linear_combination -( (-1 : P)^n * (Polynomial.X : P)^d * (Polynomial.X : P)^n * (Polynomial.X : P)^(d*n+tri n)) * hh

theorem phi_eq :
    phi R d - tau (phi R d) =
      (PowerSeries.X : S) * ((PowerSeries.C : P →+* S) ((Polynomial.X : P)^(d+R+1)) * tau (tau (phi R d)) - (PowerSeries.C : P →+* S) ((Polynomial.X : P)^d) * tau (phi R d)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => rw [map_sub, cf_tau, pow_zero, one_mul, sub_self, PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [map_sub, cf_tau, PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, cf_tau, cf_tau, cf_phi, cf_phi]
    exact h_step _ _ _

theorem bg : beta R d * gam R d = 1 := by
  have ht := congrArg tau (beta_ok R d)
  rw [map_mul] at ht
  have hv := phi_eq R d
  rw [← ht, ← beta_ok R d] at hv
  apply mul_right_cancel₀ (show phi R d ≠ 0 from left_ne_zero_of_mul_eq_one (inv_ok R d))
  unfold gam
  linear_combination -hv

theorem e_beta : E (beta R d) * gam R d = tau (lam R d) - lam R d := by
  have h := congrArg E (beta_ok R d)
  rw [e_prod, e_tau, ← lam_ok, map_mul, ← beta_ok] at h
  have hne : phi R d ≠ 0 := left_ne_zero_of_mul_eq_one (inv_ok R d)
  have he : E (beta R d) = (tau (lam R d) - lam R d)*beta R d := by
    apply mul_right_cancel₀ hne
    linear_combination h
  rw [he, mul_assoc, bg, mul_one]

theorem conv (f g : S) (n : ℕ) :
    (fun i => (PowerSeries.coeff (R := P) i)) n (f*g) = ∑ j ∈ range (n+1), (fun i => (PowerSeries.coeff (R := P) i)) j f * (fun i => (PowerSeries.coeff (R := P) i)) (n-j) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (fun i => (PowerSeries.coeff (R := P) i)) i f * (fun i => (PowerSeries.coeff (R := P) i)) j g) n

theorem lam_zero : (fun i => (PowerSeries.coeff (R := P) i)) 0 (lam R d) = 0 := by
  rw [lam, conv]
  simp [e_cf]

theorem log_eq (t : ℕ) : (↑(2*t) : P)*H R d t =
    ∑ j ∈ range t, (fun i => (PowerSeries.coeff (R := P) i)) (j+1) (lam R d) * H R d (t-1-j) := by
  have h := congrArg ((fun i => (PowerSeries.coeff (R := P) i)) t) (lam_ok R d)
  rw [conv, e_cf, cf_phi, sum_range_succ', lam_zero, zero_mul, add_zero] at h
  rw [← h]
  apply sum_congr rfl
  intro j hj
  rw [cf_phi, show t-(j+1) = t-1-j by omega]

theorem beta_eq : beta R d = 1 + (PowerSeries.X : S) *
    ((PowerSeries.C : P →+* S) ((Polynomial.X : P)^d) * beta R d - (PowerSeries.C : P →+* S) ((Polynomial.X : P)^(d+R+1)) * (beta R d * tau (beta R d))) := by
  have h := bg R d
  unfold gam at h
  linear_combination h

theorem beta_zero : (fun i => (PowerSeries.coeff (R := P) i)) 0 (beta R d) = 1 := by
  rw [beta_eq, map_add, PowerSeries.coeff_zero_one, PowerSeries.coeff_zero_X_mul, add_zero]

def mb (i : ℕ) := mass ((fun i => (PowerSeries.coeff (R := P) i)) i (beta R d))

theorem mass_one : mass (1 : P) = 1 := by
  have hh : (1 : P).support = {0} := by simpa using (support_X_pow (R := ℤ) 0)
  rw [mass, hh]
  simp

theorem mb_zero : mb R d 0 = 1 := by
  rw [mb, beta_zero, mass_one]

theorem mb_step (n : ℕ) : mb R d (n+1) ≤ mb R d n +
    ∑ i ∈ range (n+1), mb R d i * mb R d (n-i) := by
  unfold mb
  conv_lhs => rw [beta_eq, map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add,
    PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, conv]
  refine (mass_sub _ _).trans (add_le_add (mass_shift _ _) ((mass_shift _ _).trans ?_))
  refine (mass_sum _ _).trans (sum_le_sum fun i _ => ?_)
  rw [cf_tau]
  exact (mass_mul _ _).trans (mul_le_mul_of_nonneg_left (mass_shift _ _) (mass_nn _))

theorem mb_scale (n : ℕ) : (∑ i ∈ range (n+1), mb R d i / 6^i) ≤ 2 :=
  scaled (mb R d) (fun _ => mass_nn _) (mb_zero R d) (mb_step R d) n

theorem mb_bound (n : ℕ) : mb R d n ≤ 2 * 6^n := by
  apply (div_le_iff₀ (by positivity : 0 < (6:ℚ)^n)).mp
  refine le_trans ?_ (mb_scale R d n)
  exact single_le_sum (f := fun i => mb R d i / 6^i)
    (fun i _ => div_nonneg (mass_nn _) (by positivity)) (mem_range.mpr (by omega : n < n+1))

theorem mg_bound (n : ℕ) : mass ((fun i => (PowerSeries.coeff (R := P) i)) n (gam R d)) ≤ 6^n := by
  cases n with
  | zero =>
    rw [gam, map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_one]
    simp [mass_one]
  | succ n =>
    rw [gam, map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add,
      PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul, cf_tau]
    have h : mass ((fun i => (PowerSeries.coeff (R := P) i)) n ((PowerSeries.C : P →+* S) ((Polynomial.X : P)^d))) ≤ 1 := by
      rw [PowerSeries.coeff_C]
      split <;> simp [mass]
    refine (mass_sub _ _).trans ((add_le_add
      ((mass_shift _ _).trans ((mass_shift _ _).trans (mb_bound R d n))) h).trans ?_)
    rw [pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1:ℚ) ≤ 6) (n := n)]

theorem calc_bound (n : ℕ) :
    mass ((fun i => (PowerSeries.coeff (R := P) i)) n (E (beta R d) * gam R d)) ≤ (2*n : ℚ)*6^n := by
  have tail : (∑ i ∈ range n, mb R d (i+1) / 6^(i+1)) ≤ 1 := by
    have h := mb_scale R d n
    rw [sum_range_succ', mb_zero, pow_zero, div_one] at h
    linarith
  rw [conv, sum_range_succ', e_cf _ 0]
  simp only [mul_zero, Nat.cast_zero, zero_mul, add_zero]
  refine (mass_sum _ _).trans ?_
  have step := mul_le_mul_of_nonneg_left tail (by positivity : (0:ℚ) ≤ 2*n*6^n)
  rw [mul_one, mul_sum] at step
  refine le_trans ?_ step
  apply sum_le_sum
  intro i hi
  have hin : i+1 ≤ n := mem_range.mp hi
  rw [e_cf]
  refine (mass_mul _ _).trans ((mul_le_mul (mass_nat _ _) (mg_bound R d (n-(i+1)))
    (mass_nn _) (mul_nonneg (by positivity) (mass_nn _))).trans ?_)
  calc
    _ ≤ 2*(n:ℚ)*mb R d (i+1)*6^(n-(i+1)) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, mb]
      have h := mass_nn ((fun i => (PowerSeries.coeff (R := P) i)) (i+1) (beta R d))
      gcongr
    _ = _ := by
      rw [show (6:ℚ)^n = 6^(n-(i+1))*6^(i+1) by rw [← pow_add, Nat.sub_add_cancel hin]]
      field_simp

theorem lam_bound (j : ℕ) (hj : 0 < j) (i : ℕ) :
    |((fun i => (PowerSeries.coeff (R := P) i)) j (lam R d)).coeff i| ≤ (j:ℤ)*6^j := by
  have h := calc_bound R d j
  rw [e_beta, map_sub, cf_tau] at h
  have hi := (mass_half ((fun i => (PowerSeries.coeff (R := P) i)) j (lam R d)) j hj i).trans h
  have he : |(((fun i => (PowerSeries.coeff (R := P) i)) j (lam R d)).coeff i : ℚ)| ≤ (j:ℚ)*6^j := by linarith
  exact_mod_cast he

end
end LogEst

namespace LogEst

def band (R d n : ℕ) (p : ℤ[X]) : Prop :=
  ∀ i, p.coeff i ≠ 0 → n*d ≤ i ∧ i ≤ n*(d+R+n)

variable {R d : ℕ}

theorem band_mul {a b : ℕ} {p v : ℤ[X]} (hp : band R d a p) (hv : band R d b v) :
    band R d (a+b) (p*v) := by
  intro i hi
  rw [coeff_mul] at hi
  obtain ⟨⟨j,l⟩, h, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have he : j+l=i := by simpa using h
  obtain ⟨hj,hl⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨u,w⟩ := hp j hj
  obtain ⟨v1,v2⟩ := hv l hl
  constructor <;> nlinarith

theorem band_const (R d : ℕ) (u : ℤ) : band R d 0 (C u) := by
  intro i hi
  by_cases h : i = 0
  · simp [h]
  · rw [coeff_C] at hi
    simp [h] at hi

theorem band_H (R d n : ℕ) : band R d n (H R d n) := by
  rw [H, mul_assoc]
  have h : (-1 : ℤ[X])^n = C ((-1:ℤ)^n) := by simp
  rw [h, ← Nat.zero_add n] -- the index of the product
  refine band_mul (band_const R d _) ?_
  intro i hi
  rw [coeff_X_pow_mul'] at hi
  split at hi
  next h =>
    have hh := le_natDegree_of_ne_zero hi
    rw [(q_monic (by omega : 0+n ≤ R+(0+n))).natDegree_eq,
      show R+(0+n)-(0+n) = R by omega] at hh
    simp only [zero_add] at *
    have ht : tri n ≤ n*n := (Nat.div_le_self _ 2).trans
      (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    have he : i ≤ n * R + (d*n+tri n) := by omega
    constructor <;> nlinarith
  next => contradiction

theorem band_induct (R d : ℕ) (L : ℕ → ℤ[X]) (h0 : L 0 = 0)
    (recL : ∀ t : ℕ, (↑(2*t) : ℤ[X]) * H R d t =
      ∑ j ∈ range t, L (j+1) * H R d (t-1-j)) (n : ℕ) :
    band R d n (L n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => intro i hi; simp [h0] at hi
    | succ n =>
      have e := recL (n+1)
      rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
        show H R d 0 = 1 by simp [H, qbinom, tri], mul_one] at e
      rw [show L (n+1) = ((↑(2*(n+1)) : ℤ[X]) * H R d (n+1)) -
        ∑ j ∈ range n, L (j+1)*H R d (n-j) by rw [e]; ring]
      intro i hi
      by_contra hb
      have hh : (((↑(2*(n+1)) : ℤ[X]) * H R d (n+1))).coeff i = 0 := by
        have h := band_mul (band_const R d ((2*(n+1) : ℕ) : ℤ)) (band_H R d (n+1))
        simp only [zero_add, map_natCast] at h
        exact not_not.mp (mt (h i) hb)
      rw [coeff_sub, hh, finsetSum_coeff, sum_eq_zero, sub_zero] at hi
      · contradiction
      · intro j hj
        have h := band_mul (ih (j+1) (by have := mem_range.mp hj; omega)) (band_H R d (n-j))
        rw [show j+1+(n-j) = n+1 by have := mem_range.mp hj; omega] at h
        exact not_not.mp (mt (h i) hb)

end LogEst

open LogEst in
theorem log_bound (R d : ℕ) : ∃ L : ℕ → ℤ[X], HasLog R d L := by
  let L : ℕ → ℤ[X] := fun j => PowerSeries.coeff j (lam R d)
  refine ⟨L, log_eq R d, ?_⟩
  intro j hj i
  exact ⟨lam_bound R d j hj i, band_induct R d L (lam_zero R d) (log_eq R d) j i⟩

theorem enough (n k : ℕ) (hk : 32*n ≤ k) : ∀ i, 0 ≤ (U n k k).coeff i := by
  rw [decompose]
  apply pos_sum
  intro r hr
  apply pos_sum
  intro l hl
  simp only [mem_range] at hr hl
  apply pos_mul (pos_mul (pos_mul (pos_x _) (pos_q _ _)) (pos_q _ _))
  obtain ⟨L, hL⟩ := log_bound (r+k) (r+k-l)
  rw [← F_range]
  intro i
  rw [← wt_nat]
  refine (positive (s := n-r-l) hL (by omega) (by omega) _ _ ?_ _).1
  simp [arena]

def W (n k s : ℕ) := (X:ℤ[X])^((k+k)*s) * qbinom (k+(n-s)) k

def J (n k s m : ℕ) :=
  let h := k+(n-s)
  let b := s-2*m
  X^((b+m)^2+m^2)*qbinom (b+(2*h+2*m)) b*qbinom (m+h) m*
    (∏ a ∈ range m, (1-X^(h+a+1)))

theorem regroup (n k : ℕ) :
    U n k k = ∑ s ∈ range (n+1), W n k s * ∑ m ∈ range (s/2+1), J n k s m := by
  rw [expand]
  simp only [mul_sum]
  conv_lhs => rw [sum_sigma']
  conv_rhs => rw [sum_sigma']
  refine sum_bij' (fun ⟨j,c⟩ _ => ⟨j+c,c⟩) (fun ⟨s,m⟩ _ => ⟨s-m,m⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j,c⟩ h
    simp only [mem_sigma,mem_range] at h ⊢
    omega
  · rintro ⟨s,m⟩ h
    simp only [mem_sigma,mem_range] at h ⊢
    omega
  · rintro ⟨j,c⟩ h
    simp
  · rintro ⟨s,m⟩ h
    simp only [mem_sigma,mem_range] at h ⊢
    rw [Nat.sub_add_cancel (by omega)]
  · rintro ⟨j,c⟩ h
    simp only [mem_sigma,mem_range] at h ⊢
    simp only [src, ← mul_sum, ← block, Nat.sub_add_cancel (show c ≤ n+k-j by omega)]
    let a := n-(j+c)
    have hv : qbinom (n+k-j) k * qbinom (n-j) c =
        qbinom (k+(n-(j+c))) k * qbinom (c+(k+(n-(j+c)))) c := by
      have e := factor a 0 c k (Nat.zero_le _)
      simp only [zero_add,qbinom,OMA.R_mo_85863_R2.Previous.diag,mul_one] at e
      rw [show n+k-j=a+c+k by unfold a; omega, show n-j=a+c by unfold a; omega,
        show c+(k+(n-(j+c)))=a+k+c by unfold a; omega,
        show k+(n-(j+c))=a+k by unfold a; omega]
      exact e
    have hp : qbinom (n+k-j) c * qPoch c = ∏ a ∈ range c, (1-X^(k+(n-(j+c))+a+1)) := by
      rw [show n+k-j=k+(n-(j+c))+c by omega, block, ← finite]
      exact prod_congr rfl fun i _ => by rw [show k+(n-(j+c))+1+i=k+(n-(j+c))+i+1 by omega]
    simp only [W, J]
    rw [show j+c-2*c=j-c by omega, show j-c+c=j by omega,
        show 2*n+2*k-j-c=j-c+(2*(k+(n-(j+c)))+2*c) by omega, ← hp]
    have hx : (X:ℤ[X])^(j^2+(k+k)*j) * X^(c^2+(k+k)*c) =
        X^((k+k)*(j+c))*X^(j^2+c^2) := by
      rw [← pow_add, ← pow_add]
      congr 1
      ring
    linear_combination
      qbinom (n+k-j) k * qbinom (n-j) c * qbinom (j-c+(2*(k+(n-(j+c)))+2*c)) (j-c) *
        qbinom (n+k-j) c * qPoch c * hx +
      (X:ℤ[X])^((k+k)*(j+c))*X^(j^2+c^2) * qbinom (j-c+(2*(k+(n-(j+c)))+2*c)) (j-c) *
        qbinom (n+k-j) c * qPoch c * hv

theorem split_terms (n k : ℕ) :
    U n k k = (∑ s ∈ range (n+1), W n k s * (∑ v ∈ range (s/2), J n k s (v+1))) +
      ∑ s ∈ range (n+1), W n k s * (X^(s^2)*qbinom (s+2*(k+(n-s))) s) := by
  rw [regroup,←sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rw [sum_range_succ',mul_add]
  simp [J,qbinom]

end QPacket

open Polynomial Finset OMA.S_mo_85863 QPacket

theorem OMA.solution : OMA.R_mo_85863_R2_H2_R1.H1 := by
  intro n k i hk
  have hp := QPacket.enough n k hk i
  rw [split_terms, coeff_add] at hp
  exact neg_le_iff_add_nonneg'.mpr hp

end
