import OMAStatements.S_oeis_a337828
import Mathlib

open OMA.S_oeis_a337828
namespace OMA.Aux337828

def expVal : List Bool → ℕ
  | [] => 0
  | b::bs => 2*expVal bs+(if b then 1 else 0)

def powBase (n a : ℕ) : List Bool → ℕ
  | [] => 1%n
  | b::bs => let v := powBase n a bs; ((v*v)*(if b then a else 1))%n

lemma base_cast (n a : ℕ) (bits : List Bool) : (powBase n a bits : ZMod n) = (a:ZMod n)^(expVal bits) := by
  induction bits with
  | nil => simp [expVal,powBase,ZMod.natCast_mod]
  | cons b l ih =>
    cases b <;> simp [expVal,powBase,ZMod.natCast_mod,ih,pow_add,pow_mul,pow_two,mul_comm] <;> simp [mul_pow]


def witness : ℕ := 20191131713427604000963486078006797471037019865997781340997817973713778980273222621791375223824336547851562501
def factorA : ℕ := 917222521924832680188571402060118792217133618164062501
def factorB : ℕ := 22013340526195984324525713649442851013211206835937500001
def exponentBits : List Bool := [false,true,false,false,false,false,false,false,true,true,true,false,true,true,false,false,false,true,true,false,false,false,true,true,false,false,false,true,true,false,true,true,false,false,true,true,false,false,false,false,false,false,false,true,true,true,true,false,false,true,true,true,false,true,true,false,true,true,false,true,false,true,false,false,false,false,true,false,true,false,false,true,false,true,false,true,false,true,true,true,true,false,false,true,true,true,false,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,false,false,false,true,false,false,true,false,false,true,true,false,true,false,true,false,true,true,true,false,false,true,false,true,false,false,true,true,false,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,false,false,true,false,false,false,true,true,true,false,true,false,false,true,true,false,true,true,true,false,true,true,true,false,true,true,false,false,false,true,true,false,true,true,false,false,true,false,true,false,false,true,true,false,false,true,true,false,true,false,true,false,true,true,false,false,true,true,false,false,false,true,false,false,false,false,true,true,false,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false,false,true,true,false,false,false,false,false,true,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,false,false,true,false,false,false,false,true,false,false,true,true,false,false,true,true,true,false,false,false,false,true,false,false,false,true,false,false,false,true,false,true,true,true,false,false,true,true,true,true,true,true,true,true,true,false,false,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,false,true,false,true,false,true,false,true,false,true,true,false,false,false,false,false,false,true,true,false,true,false,true,true,false,false,false,true,false,true,true,true,false,false,false,true,true,false,false,true,false,false,false,true]

theorem multiple_from_bits (n a e : ℕ) (bs : List Bool)
    (he : expVal bs=e) (h : (powBase n a bs+1)%n=0) : n∣a^e+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have z := (ZMod.natCast_eq_zero_iff _ n).mpr (Nat.dvd_of_mod_eq_zero h)
  push_cast at z ⊢
  rwa [base_cast,he] at z

theorem witness_term : IsTerm witness := by
  refine ⟨by decide,by decide,?_⟩
  apply multiple_from_bits _ _ _ exponentBits
  · decide +kernel
  · decide +kernel

theorem witness_composite : ¬witness.Prime := by
  have ha : factorA≠1 := by decide
  have hb : factorB≠1 := by decide
  have eq : witness=factorA*factorB := by decide +kernel
  rw [eq,Nat.prime_mul_iff]
  tauto

end OMA.Aux337828

theorem OMA.disproof : ¬(type_of% @OMA.S_oeis_a337828.main) := by
  intro h
  exact OMA.Aux337828.witness_composite (((h _).mp OMA.Aux337828.witness_term).1)
