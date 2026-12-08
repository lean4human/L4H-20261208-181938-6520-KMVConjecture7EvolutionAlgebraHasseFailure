import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.NumberTheory.Padics.PadicNumbers

open Module

/-- Bilinear multiplication on a vector space. -/
abbrev KMVConjecture7.Product (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  V →ₗ[K] V →ₗ[K] V

open KMVConjecture7

/-- Perfection means that the pair products span the algebra. -/
def KMVConjecture7.Perfect {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (mul : Product K V) : Prop :=
  Submodule.span K {z | ∃ x y, mul x y = z} = ⊤

def KMVConjecture7.IsNaturalBasis {n : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]
    (mul : Product ℚ V) (b : Basis (Fin n) ℚ V) : Prop :=
  ∀ i j, i ≠ j → mul (b i) (b j) = 0

structure KMVConjecture7.RationalEvolutionAlgebra where
  Carrier : Type
  [addCommGroup : AddCommGroup Carrier]
  [rationalModule : Module ℚ Carrier]
  [finiteDimensional : FiniteDimensional ℚ Carrier]
  multiplication : Product ℚ Carrier
  natural : ∃ n : ℕ, ∃ b : Basis (Fin n) ℚ Carrier, IsNaturalBasis multiplication b

instance (A : RationalEvolutionAlgebra) : AddCommGroup A.Carrier := A.addCommGroup
instance (A : RationalEvolutionAlgebra) : Module ℚ A.Carrier := A.rationalModule

/-- Any linear equivalence preserving multiplication is an algebra isomorphism. -/
def KMVConjecture7.Isomorphic {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (mulA : Product K V) (mulB : Product K W) : Prop :=
  ∃ f : V ≃ₗ[K] W, ∀ x y, f (mulA x y) = mulB (f x) (f y)

/-- Isomorphism after tensoring the rational spaces and their products with K. -/
def KMVConjecture7.IsomorphicOver (K : Type) [Field K] [Algebra ℚ K]
    (A B : RationalEvolutionAlgebra) : Prop :=
  Isomorphic (LinearMap.BilinMap.baseChange K A.multiplication)
    (LinearMap.BilinMap.baseChange K B.multiplication)

/-- Kaygorodov–Martín González–Viruel, Conjecture 7. -/
def wishpool_target_prop : Prop :=
  ∃ A B : RationalEvolutionAlgebra,
    Perfect A.multiplication ∧ Perfect B.multiplication ∧
    IsomorphicOver ℝ A B ∧
    (∀ (p : ℕ) (hp : p.Prime),
      letI : Fact p.Prime := ⟨hp⟩
      IsomorphicOver (Padic p) A B) ∧
    ¬ Isomorphic A.multiplication B.multiplication
