# Teorema #201 de MILO — Reducción Periódica Universal de Potencias Gaussianas sobre Anillos Conmutativos (`gp_mod_period`)

**Autor / Author:** Guillermo Antonio Rojas Avilés — MILO, Honda, Tolima, Colombia ([cuadradosmagicos3x3.com](https://cuadradosmagicos3x3.com/))  
**Fecha / Date:** 19 de diciembre de 2026 (hora local de Honda, Tolima)  
**Ubicación en MILO / Location in MILO:** Índice Maestro `#201`, Sección `Código #1`, fuente original `FORMAL_N3/Codigo01_MILO661_Bloque1_Mod7_Normas_Barrera.lean` (líneas 63--70)  
**Verificación formal / Formal verification:** Lean 4.36.0 + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, únicamente axiomas constructivos `[propext]` y `[propext, Quot.sound]`, sin `Classical.choice`) + verificación simbólica y aritmética exacta en SymPy.

---

## Español

### Descripción científica

El **Teorema `#201` de MILO** (`gp_mod_period`) establece la ley universal de reducción periódica para potencias en el anillo gaussiano $G(R) = R \times R$ sobre **cualquier anillo conmutativo $R$**, dentro del Bloque Modular 1 del Código `#1` ($L = 5^a \cdot 17 \cdot 661$) en el Nivel 3 ($N_3$) del proyecto MILO sobre cuadrados mágicos $3\times 3$ de nueve cuadrados perfectos estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, ocho sumas mágicas iguales y primitividad).

Dada la multiplicación gaussiana $\mathrm{gm}((a, b), (c, d)) = (ac - bd, ad + bc)$ y la potenciación recursiva $\mathrm{gp}(z, 0) = (1, 0)$, $\mathrm{gp}(z, n + 1) = \mathrm{gm}(\mathrm{gp}(z, n), z)$, el Teorema `#201` demuestra que si $z \in G(R)$ tiene período $T \in \mathbb{N}$ ($\mathrm{gp}(z, T) = (1, 0)$), entonces para todo exponente natural $n \in \mathbb{N}$:
$$\mathrm{gp}(z, n) = \mathrm{gp}(z, n \bmod T).$$

Además del extracto puro `gp_mod_period`, el archivo verificado `Teorema201ReduccionPeriodicaVerificado.lean` formaliza cuatro motores estructurales y un teorema maestro:

- **Motor 1 (`reduccion_congruencia_y_potencias`):** invariancia por congruencia ($a \equiv b \pmod T \implies \mathrm{gp}(z, a) = \mathrm{gp}(z, b)$), invariancia por desplazamiento ($\mathrm{gp}(z, a + Tk) = \mathrm{gp}(z, a)$) y ley de potencias iteradas ($\mathrm{gp}(z, ab) = \mathrm{gp}(\mathrm{gp}(z, a), b)$).
- **Motor 2 (`reduccion_semiperiodo_signo`):** si $z$ posee semiperíodo con cambio de signo ($\mathrm{gp}(z, h) = (-1, 0)$), entonces automáticamente tiene período $2h$, satisface $\mathrm{gp}(z, n + h) = \mathrm{gn}(\mathrm{gp}(z, n))$ y reduce todo exponente a $n \bmod 2h$.
- **Motor 3 (`instanciacion_codigo1_mod7_y_mod191`):** instanciación directa sobre los dos generadores reales del Bloque 1 del Código `#1`: $h_{5,7} = (0, 1) \in G(\mathbb{Z}/7\mathbb{Z})$ (semiperíodo $2$, período $4$) y $h_{5,191} = (15, 106) \in G(\mathbb{Z}/191\mathbb{Z})$ (semiperíodo $8$, período $16$).
- **Motor 4 (`necesidad_hipotesis_hT_teorema_201`):** testigo exacto en $G(\mathbb{Z})$ ($z = (0, 1)$, $T = 2$) que demuestra la necesidad estricta de $\mathrm{gp}(z, T) = (1, 0)$, pues $\mathrm{gp}((0, 1), 2) = (-1, 0) \ne (1, 0) = \mathrm{gp}((0, 1), 2 \bmod 2)$.
- **Teorema Maestro (`teorema_201_maestro`):** integración formal completa de todos los motores.

### Delimitación honesta del alcance

Este paquete certifica de forma incondicional la ley de reducción periódica gaussiana (`gp_mod_period`), su extensión a semiperíodos con signo y sus instanciaciones sobre $\mathbb{Z}/7\mathbb{Z}$ y $\mathbb{Z}/191\mathbb{Z}$ en el Bloque 1 del Código `#1`. No cierra por sí solo la totalidad de $N_3$ ni resuelve el problema abierto $9/9$ estrictamente positivo para centros con $\omega(E) \ge 4$.

### Contenido del paquete (12 archivos)

1. `Articulo_Cientifico_Teorema_201.pdf` — Artículo científico compilado en PDF (A4, márgenes exactos de `2.5 cm`).
2. `Articulo_Cientifico_Teorema_201.tex` — Fuente LaTeX del artículo científico.
3. `Demostracion_Completa_Teorema_201.pdf` — Demostración completa autocontenida en PDF (A4, márgenes exactos de `2.5 cm`).
4. `Demostracion_Completa_Teorema_201.tex` — Fuente LaTeX de la demostración completa.
5. `README.md` — Documentación científica bilingüe (este archivo).
6. `Teorema201ReduccionPeriodica.lean` — Extracto puro en Lean 4 del Teorema `#201`.
7. `Teorema201ReduccionPeriodicaVerificado.lean` — Objetivo Lake con los cuatro motores estructurales y el Teorema Maestro.
8. `VERIFICACION_FINAL_LEAN.txt` — Acta de verificación formal y auditoría de axiomas.
9. `verificacion_lean_registro.txt` — Registro literal de la compilación serial en Lean 4.36.0.
10. `lakefile.lean` — Configuración del paquete Lake `Teorema201ReduccionPeriodica`.
11. `lake-manifest.json` — Manifiesto de dependencias fijado a Mathlib `v4.36.0`.
12. `lean-toolchain` — Cadena de herramientas `leanprover/lean4:v4.36.0`.

---

## English

### Scientific Overview

**Theorem `#201` of MILO** (`gp_mod_period`) establishes the universal periodic exponent reduction for Gaussian powers in $G(R) = R \times R$ over any commutative ring $R$ within Code `#1` Block 1 ($L = 5^a \cdot 17 \cdot 661$, Level 3) of MILO's strictly positive $3\times 3$ magic square of squares project ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, eight equal magic sums, and primitivity): if $\mathrm{gp}(z, T) = (1, 0)$, then $\mathrm{gp}(z, n) = \mathrm{gp}(z, n \bmod T)$ for all $n \in \mathbb{N}$.

The verified module proves congruence/shift invariance and iterated-power laws, half-period sign-flip reduction ($\mathrm{gp}(z, h) = (-1, 0)$), direct instantiations for $h_{5,7} \in G(\mathbb{Z}/7\mathbb{Z})$ (period $4$) and $h_{5,191} \in G(\mathbb{Z}/191\mathbb{Z})$ (period $16$), and strict necessity of $\mathrm{gp}(z, T) = (1, 0)$ via $z = (0, 1) \in G(\mathbb{Z})$, $T = 2$.

### Honest Scope Delimitation

This package unconditionally certifies Theorem `#201` and its four structural engines in Code `#1` Block 1. It does not by itself close $N_3$ globally or resolve the general strictly positive $9/9$ problem for centers with $\omega(E) \ge 4$.

### Verification

- **Lean 4.36.0 + Mathlib:** serial compilation (`LEAN_NUM_THREADS=1`, `-j 1`), `EXIT_CODE_1 = 0`, `EXIT_CODE_2 = 0`, `0` errors, `0` warnings, `0 sorry`, `0 sorryAx`, no `native_decide`, constructive axioms only (`[propext]` and `[propext, Quot.sound]`).
- **SymPy:** exact symbolic and arithmetic verification (`PRUEBAS/verificar_teorema_201_sympy.py`, `TEOREMA_201_SYMPY_OK`).
