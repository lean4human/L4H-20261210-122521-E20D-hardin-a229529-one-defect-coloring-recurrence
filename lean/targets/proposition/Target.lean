import Mathlib

abbrev HardinA229529Row (q k : ℕ) := Fin k → Fin q

/-- Horizontal column pairs within each row. -/
def hardinA229529Horizontal : Finset (Fin 3 × Fin 3) :=
  Finset.univ.image fun j : Fin 2 => (j.castSucc, j.succ)

def hardinA229529Antidiagonal : Finset (Fin 3 × Fin 3) :=
  Finset.univ.image fun j : Fin 2 => (j.succ, j.castSucc)

/-- Column pairs from the earlier row to the next, in both diagonal directions. -/
def hardinA229529Between : Finset (Fin 3 × Fin 3) :=
  hardinA229529Antidiagonal ∪ hardinA229529Antidiagonal.image Prod.swap

def hardinA229529BondDefects {q k : ℕ} (E : Finset (Fin k × Fin k))
    (r t : HardinA229529Row q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def hardinA229529TailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    HardinA229529Row q k → List (HardinA229529Row q k) → ℕ
  | _, [] => 0
  | r, t :: ts =>
    hardinA229529BondDefects V r t + hardinA229529BondDefects H t t +
      hardinA229529TailDefects H V t ts

def hardinA229529Defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (HardinA229529Row q k) → ℕ
  | [] => 0
  | r :: rs => hardinA229529BondDefects H r r + hardinA229529TailDefects H V r rs

/-- Every smaller colour has appeared earlier in the given order. -/
def hardinA229529Canonical {C : Type*} [LT C] {k : ℕ} (P : C → Fin k) : Prop :=
  ∀ i b, b < P i → ∃ j, j < i ∧ P j = b

/-- The count of row-major normalized arrays with exactly one monochromatic bond. -/
def hardinA229529Count (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin n × Fin 3 → Fin 3 =>
    @hardinA229529Canonical (Fin n × Fin 3)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by unfold hardinA229529Canonical; infer_instance
  (Finset.univ.filter fun A : Fin n × Fin 3 → Fin 3 =>
    hardinA229529Defects hardinA229529Horizontal hardinA229529Between
      (List.ofFn fun i j => A (i, j)) = 1 ∧
    (@hardinA229529Canonical (Fin n × Fin 3)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

/-- The empirical recurrence in OEIS A229529, with index written as n + 6. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (hardinA229529Count (n + 6) : ℤ) =
      10 * hardinA229529Count (n + 5) - 29 * hardinA229529Count (n + 4) +
      20 * hardinA229529Count (n + 3) - 4 * hardinA229529Count (n + 2)
