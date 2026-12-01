# Projeto: formalização em Lean 4 do Problema de Erdős #348

> Ficheiro de contexto para o Claude Code. Fica na raiz do repositório e deve ser mantido
> atualizado (secção "Estado") no fim de cada sessão.

## Quem sou e como quero trabalhar

- Chamo-me Manuel. Sou licenciado em Engenharia Informática e estou no mestrado em Matemática e
  Finanças Computacionais (NOVA FCT). Tenho pouca experiência com Lean.
- Quero pôr isto no CV para candidaturas a programas quantitativos. Por isso preciso de **perceber
  a matemática de cada passo** e de a saber explicar num quadro. Não quero só código que compila.
- Fala comigo em português de Portugal. O código, os nomes e os comentários em Lean ficam em inglês.
- Depois de cada lema importante, explica a ideia matemática em 2 ou 3 frases. Quando houver um
  lema curto e instrutivo, propõe que seja eu a tentar primeiro.
- Uso Windows e PowerShell. Pede-me sempre confirmação antes de instalar o que quer que seja.
- Prefiro explicações concisas e estruturadas, a partir dos primeiros princípios. Corrige-me quando
  me engano.

## Objetivo e entregáveis

1. **Um repositório GitHub meu**, público, com a prova completa (sem `sorry`) do enunciado do
   Erdős #348, seguindo o template do Palomar:
   https://reservoir.lean-lang.org/@PalomarRegistry/PalomarTemplate
   - `Challenge.lean` contém o enunciado e **só pode importar Mathlib**. As definições do
     formal-conjectures (`subseqSums'`, `IsAddCompleteNatSeq'`) têm de ser copiadas para lá.
   - `Solution.lean` (e os módulos auxiliares) contém a prova.
2. **Submissão ao Palomar** (https://submit.palomar-registry.org/). Antes de submeter, ler a
   política em https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md.
3. **Um PR pequeno a `google-deepmind/formal-conjectures`** que acrescenta ao `theorem erdos_348`
   o atributo `@[formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=..."]`.
   O CONTRIBUTING desse repositório diz que provas com mais de 25 a 50 linhas não entram lá: ficam
   num repositório próprio e são ligadas através do Palomar.
4. **Um README em linguagem acessível**: o problema, a ideia da prova e a estrutura dos ficheiros,
   com uma nota transparente de que a formalização foi desenvolvida com a ajuda do Claude.

**Primeira coisa a fazer em cada sessão nova:** confirmar que ninguém publicou entretanto uma prova
formal. Ver https://www.erdosproblems.com/348, pesquisar "348" no Palomar e ver se o ficheiro
`FormalConjectures/ErdosProblems/348.lean` já tem `formal_proof`. Se houver, avisa-me antes de
continuar.

## Ambiente

- Windows. Lean via elan:
  ```powershell
  curl.exe -O --location https://raw.githubusercontent.com/leanprover/elan/master/elan-init.ps1
  powershell -ExecutionPolicy Bypass -f elan-init.ps1
  del elan-init.ps1
  git config --global core.longpaths true
  ```
- Usar caminhos curtos (por exemplo `C:\lean\...`) por causa do limite de comprimento de caminhos
  do Windows.
- Clone de referência (não é onde se trabalha):
  `git clone https://github.com/google-deepmind/formal-conjectures C:\lean\formal-conjectures`.
  Estava no commit `b95b16c` (1 dez 2026) e usa Lean `v4.33.1` com Mathlib `v4.33.1`.
- O projeto de trabalho é o meu repositório, criado a partir do template do Palomar. Usar a versão
  de Lean e de Mathlib que o template fixar e correr `lake exe cache get` antes de `lake build`.

## O enunciado

Fonte: `FormalConjectures/ErdosProblems/348.lean` (formal-conjectures). Copiar **exatamente**,
alterando só os nomes das definições:

```lean
def erdos_348.answer : Set (ℕ × ℕ) := {(m, n) : ℕ × ℕ | m < n ∧ m ≤ 1}

theorem erdos_348 :
    { (m, n) | (m) (n) (_ : m < n) (a : ℕ → ℕ) (_ : Monotone a)
      (_ : ∀ s, s.card = m → IsAddCompleteNatSeq' (Function.updateFinset a s 0))
        (_ : ∀ t, t.card = n → ¬IsAddCompleteNatSeq' (Function.updateFinset a t 0)) } =
    erdos_348.answer
```

Definições a copiar de `FormalConjecturesForMathlib/NumberTheory/AdditivelyComplete.lean`:

```lean
def subseqSums' (A : ℕ → M) : Set M := {n | ∃ B : Finset ℕ, n = ∑ i ∈ B, A i}
def IsAddCompleteNatSeq' (A : ℕ → M) : Prop := ∀ᶠ k in Filter.atTop, k ∈ subseqSums' A
```

Esse ficheiro também tem `not_isAddComplete_range_diff_of_sum_range_le`, um argumento de Graham
parecido com o das variantes de Fibonacci. Vale a pena lê-lo como referência de estilo, mas o
`Challenge.lean` não o pode importar.

### Notas sobre o enunciado formal (verificar antes de começar)

- **Índices começam em 0.** Para Fibonacci com F₁ = F₂ = 1, usar `a i = Nat.fib (i + 1)`. Para as
  potências de 2, usar `a i = 2 ^ i`.
- **Apagar um termo = pô-lo a 0** (`Function.updateFinset a s 0`). Um zero não muda o conjunto das
  somas de subconjuntos. A sequência depois da alteração já não é monótona, mas a definição de
  completude não precisa de monotonia.
- **A sequência é de naturais.** A "redução a termos positivos" do paper fica mais simples: não há
  termos negativos, só zeros. Como `a` é monótona, os zeros formam um segmento inicial.
- O conjunto de pares `s` inclui índices onde `a` já vale 0. Confirmar que isto não muda o
  significado do enunciado.
- A completude é **eventual**: são permitidas finitas exceções.

## A matemática

Fonte: J. Geneson, *Deletion thresholds and exponential examples for complete sequences*,
arXiv:2609.25107 (2026), Teorema 1. **Lê o PDF original antes de formalizar cada parte.** O resumo
abaixo foi feito a partir de uma leitura automática do paper e pode ter imprecisões. As secções
marcadas ⚠ são as mais delicadas.

**Teorema 1.** Para 0 ≤ m < n, existe uma sequência não decrescente que continua completa depois
de apagar quaisquer m termos e fica incompleta depois de apagar quaisquer n termos se e só se m ≤ 1.

Notação:
- FS(A) é o conjunto das somas de subconjuntos (finitos, índices distintos, inclui 0).
- S_j = b₁ + … + b_j são as somas dos prefixos.
- P_j = FS(b₁, …, b_j).
- δ_j = S_j − b_{j+1} é a folga do prefixo j.

### Lema base (usado em todo o lado)

**Monotonia.** Se D ⊆ E, então FS(A∖E) ⊆ FS(A∖D). Logo:
- se A é completa depois de apagar quaisquer m termos, é completa depois de apagar quaisquer m′ ≤ m
  termos;
- se A é incompleta depois de apagar quaisquer 2 termos, é incompleta depois de apagar quaisquer
  n ≥ 2 termos.

### Direção ⊇ (construções): fazer primeiro

**(0, n): potências de 2.**
- **Completa:** todo o natural tem representação binária. Procurar em Mathlib algo como
  `Nat.bitIndices` e `Nat.twoPowSum_bitIndices`.
- **Incompleta depois de apagar 2^j:** os termos restantes são < 2^j (com soma 2^j − 1) ou
  múltiplos de 2^{j+1}. Então nenhuma soma é ≡ 2^j (mod 2^{j+1}), o que dá infinitos inteiros em
  falta.
- Para n termos, usar a monotonia.
- O paper diz "n > 1", mas o argumento também cobre n = 1.

**(1, n): Fibonacci 1, 1, 2, 3, 5, …**
- Identidade: Σ_{r≤k} F_r = F_{k+2} − 1.
- **Critério de Brown:** se c₁ = 1, a sequência é não decrescente e c_{k+1} ≤ 1 + Σ_{r≤k} c_r,
  então todo o inteiro em [0, Σ c_r] é soma de um subconjunto do prefixo. Prova por indução: se
  [0, S] está coberto e c ≤ S + 1, então [0, S] ∪ [c, c + S] = [0, S + c].
- **Apagar um termo F_j deixa a sequência completa.** Para s > j, os termos que restam antes de F_s
  somam F_{s+1} − 1 − F_j. O critério pede F_s ≤ F_{s+1} − F_j, ou seja, F_{s−1} ≥ F_j, o que vale
  porque s − 1 ≥ j.
- **Apagar dois termos F_i, F_j (i < j) deixa a sequência incompleta.** Para t ≥ 0 e 1 ≤ d ≤ F_i,
  os números x_t(d) = F_{j+2t+1} − d estão todos em falta.
  - Base (t = 0): só se podem usar índices ≤ j, e os que restam somam F_{j+1} − 1 − F_i < x₀(d).
  - Passo (s = j + 2t): sem F_s, o total é ≤ F_{s+1} − 1 − F_i − F_j < x_t(d). Logo F_s tem de ser
    usado, e tirá-lo dá uma representação de F_{s−1} − d = x_{t−1}(d). Contradição.
  - O paper tem gralhas nesta parte: escreve F_{i+1} em vez de F_{j+1}, e F_i − F_i em vez de
    F_i − F_j.

### Direção ⊆ (impossibilidade para m ≥ 2)

**Caso limitado.** Uma sequência monótona de naturais que é limitada é eventualmente constante,
igual a c. Para ser completa, c > 0. Apagar n cópias tardias de c não altera FS, o que contradiz a
hipótese de que apagar n termos a torna incompleta. O caso em que a é identicamente 0 é trivial:
a sequência não é completa.

**Lema 3 (folga).** Se A é positiva, não decrescente, ilimitada e completa depois de apagar
qualquer termo, então δ_k → ∞ (e continua a tender para ∞ depois de qualquer apagamento finito).

Prova limpa, que corrige uma lacuna do paper: fixar i e supor que a_{k+1} ≥ S_k − a_i + 2 para
infinitos k. Então x = S_k − a_i + 1 está em falta em A∖{a_i}. Os termos com índice > k valem
≥ a_{k+1} > x, e os de índice ≤ k (sem a_i) somam S_k − a_i < x. Como S_k → ∞, isto contradiz a
completude de A∖{a_i}. Logo δ_k ≥ a_i − 1 eventualmente, e como a_i é ilimitada, δ_k → ∞.

**⚠ Teorema 2 (intervalo central).** Seja B positiva e não decrescente, com [T, ∞) ⊆ FS(B) e
δ_j → ∞. Então [T, S_N − T] ⊆ P_N para todo o N suficientemente grande.
- É a parte mais difícil e menos verificável do paper.
- O Lema 6 diz que, se x ∈ [T, S_N − T] falta em P_N, então x = S_j − u com j < N e 0 ≤ u < T. A
  prova usa complementação dentro do prefixo.
- A prova do caso ilimitado usa "estados" (j, N, E), com E ⊆ H (o conjunto finito dos números em
  falta abaixo de T), transições e um potencial Φ limitado que cresce estritamente.
- O caso limitado vem confuso no paper e tem de ser reescrito de raiz.
- **Antes de formalizar:** escrever primeiro uma prova em papel, completa, em
  `notes/central_interval.md`, e rever comigo. Se encontrares um caminho mais simples para a
  direção ⊆ que evite o Teorema 2, discute-o comigo antes de avançar.

**Lema 4 (lacunas depois de apagar).** Seja B mínima para apagamentos (apagar qualquer termo
destrói a completude) e com intervalos centrais. Então, para todo o C, existe um par de termos cujo
apagamento deixa intervalos de mais de C inteiros consecutivos em falta, arbitrariamente longe.
Ideia: escolher b_i > 2T + C. Seja Q o conjunto das somas dos termos depois de k, com um termo b_j
apagado. Q tem lacunas maiores do que L = S_k − 2T + 1, senão B não seria mínima. Combinar isto
com as somas dos primeiros k termos sem b_i.

**Proposição 5 (extensão).** Se A sobrevive a qualquer apagamento de 2 termos e A∖D é completa
(D finito), então D pode ser aumentado com mais um termo mantendo a completude. Por indução, para
todo o r existe um apagamento de r termos que deixa A completa, o que contradiz a hipótese para
r = n. A prova usa os Lemas 3 e 4 e o Teorema 2, e o facto de que FS(D) ⊆ [0, ΣD] só "encolhe"
uma lacuna de comprimento ℓ > ΣD.

## Plano por etapas

Fazer commit no fim de cada etapa. Atualizar a secção "Estado" abaixo.

0. **Setup.** Criar o repositório a partir do template do Palomar. Escrever o `Challenge.lean` com
   o enunciado e as definições copiadas, e confirmar que compila com `sorry`. Confirmar também que
   ninguém fez isto entretanto.
1. **API básica de somas de subconjuntos.**
   - Monotonia sob apagamento (`updateFinset` com um conjunto maior).
   - Somas com zeros.
   - Translação preserva a completude eventual.
   - Somas de prefixos.
   - Critério de Brown.
2. **(0, n)** com potências de 2.
3. **(1, n)** com Fibonacci. Com isto, a direção ⊇ fica completa. É um marco a celebrar e a pôr
   no GitHub logo.
4. **Redução** da direção ⊆: caso limitado e zeros iniciais.
5. **Lema 3.**
6. **Teorema 2**, primeiro em papel (ver ⚠) e depois em Lean.
7. **Lema 4, Proposição 5** e fecho do teorema.
8. **Limpeza.**
   - `#print axioms erdos_348` só pode mostrar `propext`, `Classical.choice` e `Quot.sound`.
   - Não usar `native_decide`.
   - Nenhum `sorry`.
   - Escrever o README e fazer a submissão ao Palomar e o PR ao formal-conjectures.

## Regras

- Nunca introduzir `axiom`. Nenhum `sorry` no commit final. Durante o trabalho, `sorry` só como
  andaime, e listado em "Estado".
- Lemas pequenos com nomes descritivos e docstrings. Preferir lemas gerais e reutilizáveis.
- Antes de provar algo grande, escrever o enunciado com `sorry` e confirmar comigo que diz o que
  queremos.
- Se a matemática do paper parecer errada ou incompleta, parar e discutir comigo. Não contornar.

## Estado

- [x] Etapa 0: setup (2026-12-01)
- [ ] Etapa 1: API básica de somas de subconjuntos
- `sorry` atuais (andaime): `Challenge.lean` (deliberado, fica), `Solution.lean` (`erdos_348`).
- Notas da última sessão (2026-12-01):
  - Verificado: não há prova formal. formal-conjectures `348.lean` ainda tem `sorry` e não tem
    `formal_proof`. O Palomar (`recent.json`) não tem entradas sobre o 348. O erdosproblems.com
    tem uma "proof claim" do Geneson (9 set 2026) e nenhuma formalização.
  - Projeto em `C:\lean\erdos348` (fora do OneDrive). Repositório **privado**
    `ManuelOliveiraAnao/erdos348`, criado a partir do PalomarTemplate. Lean e Mathlib estão em
    `v4.35.0-rc2`, fixados pelo template. O formal-conjectures usa `v4.33.1`.
  - O pacote passou de `PalomarTemplate` para `Erdos348`. As definições estão copiadas em
    `Challenge.lean` e em `Erdos348/Defs.lean`, e as duas cópias têm de ficar **idênticas**
    para o Comparator. Tudo vive no namespace `Erdos348` e o teorema chama-se
    `Erdos348.erdos_348`.
  - Pendente para a submissão: preencher `formalization.yaml` (até lá, o CI no GitHub falha no
    passo de validação dos metadados) e correr `verify-comparator.sh`, que precisa de Linux ou
    WSL com bwrap.
  - No PATH do PowerShell: se `lake` não for reconhecido, abrir um terminal novo ou usar
    `$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"`.
