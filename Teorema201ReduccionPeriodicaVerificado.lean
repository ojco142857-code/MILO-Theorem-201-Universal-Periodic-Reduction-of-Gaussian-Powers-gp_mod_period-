import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace MILO.Teorema201

/-!
Teorema #201 del Índice Maestro de MILO (`gp_mod_period`, Código #1,
`FORMAL_N3/Codigo01_MILO661_Bloque1_Mod7_Normas_Barrera.lean` líneas 63--70).
Integra el extracto puro `gp_mod_period` con cuatro motores estructurales:
1. Invariancia por congruencia, desplazamiento periódico y ley de potencias `gp z (a*b) = gp (gp z a) b`.
2. Reducción de semiperíodo con signo (`gp z h = (-1, 0)` → período `2*h` y cambio de signo en `n + h`).
3. Instanciación directa sobre los generadores `h5_7` (`ZMod 7`, período `4`) y `h5_191` (`ZMod 191`, período `16`).
4. Testigo exacto de necesidad estricta de la hipótesis `gp z T = (1, 0)`.
-/

abbrev G (R : Type*) := R × R

def gm {R : Type*} [CommRing R] (z w : G R) : G R :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gn {R : Type*} [CommRing R] (z : G R) : G R := (-z.1, -z.2)

def gp {R : Type*} [CommRing R] (z : G R) : Nat → G R
  | 0 => (1, 0)
  | n + 1 => gm (gp z n) z

private theorem gm_assoc {R : Type*} [CommRing R] (x y z : G R) :
    gm (gm x y) z = gm x (gm y z) := by
  apply Prod.ext
  · simp [gm]; ring
  · simp [gm]; ring

private theorem gp_add {R : Type*} [CommRing R] (z : G R) (a b : Nat) :
    gp z (a + b) = gm (gp z a) (gp z b) := by
  induction b with
  | zero => simp [gp, gm]
  | succ b ih =>
    change gm (gp z (a + b)) z = gm (gp z a) (gm (gp z b) z)
    rw [ih, gm_assoc]

private theorem gp_mul_period {R : Type*} [CommRing R] (z : G R)
    (T n : Nat) (hT : gp z T = (1, 0)) :
    gp z (T * n) = (1, 0) := by
  induction n with
  | zero => simp [gp]
  | succ n ih =>
    rw [Nat.mul_succ, gp_add, ih, hT]
    simp [gm]

/-- Teorema #201 del Índice Maestro de MILO (`gp_mod_period`). -/
theorem gp_mod_period {R : Type*} [CommRing R] (z : G R)
    (T n : Nat) (hT : gp z T = (1, 0)) :
    gp z n = gp z (n % T) := by
  calc
    gp z n = gp z (n % T + T * (n / T)) :=
      congrArg (gp z) (Nat.mod_add_div n T).symm
    _ = gm (gp z (n % T)) (gp z (T * (n / T))) := gp_add z _ _
    _ = gp z (n % T) := by rw [gp_mul_period z T (n / T) hT]; simp [gm]

/--
Motor 1 (Invariancia por congruencia, desplazamiento periódico y ley multiplicativa de potencias):
Para todo anillo conmutativo `R` y todo `z : G R` con `gp z T = (1, 0)`:
1. `a % T = b % T → gp z a = gp z b`;
2. `gp z (a + T * k) = gp z a`;
3. `gp z (a * b) = gp (gp z a) b`.
-/
theorem reduccion_congruencia_y_potencias {R : Type*} [CommRing R] (z : G R)
    (T : Nat) (hT : gp z T = (1, 0)) :
    (∀ a b : Nat, a % T = b % T → gp z a = gp z b) ∧
    (∀ a k : Nat, gp z (a + T * k) = gp z a) ∧
    (∀ a b : Nat, gp z (a * b) = gp (gp z a) b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    rw [gp_mod_period z T a hT, gp_mod_period z T b hT, hab]
  · intro a k
    rw [gp_add, gp_mul_period z T k hT]
    simp [gm]
  · intro a b
    induction b with
    | zero => simp [gp]
    | succ b ih =>
      rw [Nat.mul_succ, gp_add, ih]
      rfl

/--
Motor 2 (Reducción de semiperíodo con signo):
Si `gp z h = (-1, 0)` en `G R`, entonces `gp z (2 * h) = (1, 0)`,
`gp z (n + h) = gn (gp z n)` y `gp z n = gp z (n % (2 * h))` para todo `n : ℕ`.
-/
theorem reduccion_semiperiodo_signo {R : Type*} [CommRing R] (z : G R)
    (h : Nat) (hh : gp z h = (-1, 0)) :
    gp z (2 * h) = (1, 0) ∧
    (∀ n : Nat, gp z (n + h) = gn (gp z n)) ∧
    (∀ n : Nat, gp z n = gp z (n % (2 * h))) := by
  have h2h : gp z (2 * h) = (1, 0) := by
    have hadd : 2 * h = h + h := by omega
    rw [hadd, gp_add, hh]
    apply Prod.ext
    · simp [gm]
    · simp [gm]
  refine ⟨h2h, ?_, ?_⟩
  · intro n
    rw [gp_add, hh]
    apply Prod.ext
    · simp [gm, gn]
    · simp [gm, gn]
  · intro n
    exact gp_mod_period z (2 * h) n h2h

def h5_7 : G (ZMod 7) := (0, 1)
def h5_191 : G (ZMod 191) := (15, 106)

/--
Motor 3 (Instanciación directa sobre Código #1: `h5_7` módulo `7` y `h5_191` módulo `191`):
Aplica el Teorema #201 y el Motor 2 a los generadores reales del Bloque 1 del Código #1.
-/
theorem instanciacion_codigo1_mod7_y_mod191 :
    (∀ a : Nat, gp h5_7 a = gp h5_7 (a % 4) ∧ gp h5_7 (a + 2) = gn (gp h5_7 a)) ∧
    (∀ a : Nat, gp h5_191 a = gp h5_191 (a % 16) ∧ gp h5_191 (a + 8) = gn (gp h5_191 a)) := by
  have hp7 : gp h5_7 2 = (-1, 0) := by decide
  have hp191 : gp h5_191 8 = (-1, 0) := by decide
  have h7 := reduccion_semiperiodo_signo h5_7 2 hp7
  have h191 := reduccion_semiperiodo_signo h5_191 8 hp191
  exact ⟨fun a => ⟨h7.2.2 a, h7.2.1 a⟩, fun a => ⟨h191.2.2 a, h191.2.1 a⟩⟩

/--
Motor 4 (Necesidad estricta de la hipótesis `gp z T = (1, 0)`):
En `G ℤ`, para `z = (0, 1)` y `T = 2`, se tiene `gp z 2 = (-1, 0) ≠ (1, 0)` y
`gp z 2 ≠ gp z (2 % 2)`.
-/
theorem necesidad_hipotesis_hT_teorema_201 :
    gp ((0, 1) : G ℤ) 2 = (-1, 0) ∧
    gp ((0, 1) : G ℤ) 2 ≠ (1, 0) ∧
    gp ((0, 1) : G ℤ) 2 ≠ gp ((0, 1) : G ℤ) (2 % 2) := by
  refine ⟨by decide, by decide, by decide⟩

/--
Teorema Maestro integrado del Teorema #201 (`gp_mod_period`):
Reúne el extracto puro, la invariancia por congruencia y desplazamiento, la reducción
de semiperíodo, la instanciación sobre `ZMod 7` y `ZMod 191` y el testigo de necesidad.
-/
theorem teorema_201_maestro :
    (∀ {R : Type*} [CommRing R] (z : G R) (T n : Nat), gp z T = (1, 0) → gp z n = gp z (n % T)) ∧
    (∀ {R : Type*} [CommRing R] (z : G R) (T a b : Nat),
      gp z T = (1, 0) → a % T = b % T → gp z a = gp z b) ∧
    (∀ a : Nat, gp h5_7 a = gp h5_7 (a % 4) ∧ gp h5_191 a = gp h5_191 (a % 16)) ∧
    (gp ((0, 1) : G ℤ) 2 ≠ gp ((0, 1) : G ℤ) (2 % 2)) := by
  refine ⟨fun z T n hT => gp_mod_period z T n hT,
    fun z T a b hT hab => (reduccion_congruencia_y_potencias z T hT).1 a b hab,
    fun a => ⟨(instanciacion_codigo1_mod7_y_mod191.1 a).1,
              (instanciacion_codigo1_mod7_y_mod191.2 a).1⟩,
    necesidad_hipotesis_hT_teorema_201.2.2⟩

#print axioms gp_mod_period
#print axioms reduccion_congruencia_y_potencias
#print axioms reduccion_semiperiodo_signo
#print axioms instanciacion_codigo1_mod7_y_mod191
#print axioms necesidad_hipotesis_hT_teorema_201
#print axioms teorema_201_maestro

end MILO.Teorema201
