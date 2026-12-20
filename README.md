# Corrélations négatives dans les forêts aléatoires

On choisit une forêt couvrante non enracinée d’un graphe fini avec une probabilité proportionnelle au produit des poids de ses arêtes. Les poids sont réels et positifs ou nuls. Les sommets isolés sont admis. La loi uniforme s’obtient en donnant le poids 1 à chaque arête.

Pour deux arêtes distinctes, la conjecture de Kahn, Grimmett et Winkler demande

$$
\mathbb P(e,f\in F)\le \mathbb P(e\in F)\,\mathbb P(f\in F).
$$

**La conjecture générale reste ouverte dans ce travail.** Les notes ci-dessous proposent une borne générale assistée par calcul et des preuves exactes sous des hypothèses structurelles. Elles sont soumises à relecture.

## Résultats et démonstrations

| Document | Contenu |
| --- | --- |
| [Correlations_forets.pdf](Correlations_forets.pdf) · [LaTeX](Correlations_forets.tex) | Théorème 1, sections 1 à 6. Le rapport des probabilités est au plus **81/80** lorsque les probabilités marginales sont positives. La preuve utilise 29 choix rationnels de matrices et couvre 32 661 domaines par des inégalités polynomiales exactes. |
| [Correlations_forets.pdf](Correlations_forets.pdf) | Sections 7 et 8. Une table de masses de rapport **2427/2401** passe toute la famille de tests de la section 3. Aucune forêt aléatoire de graphe ne réalise cette table. |
| [Correlations_forets.pdf](Correlations_forets.pdf) | Théorème 2, sections 9 à 12. Le facteur **1** est obtenu lorsque chaque composante hors des quatre extrémités remplit l’une des trois conditions décrites ci-dessous. |
| [RCproof.pdf](RCproof.pdf) · [LaTeX](RCproof.tex) | Preuve en anglais pour les roues à poids arbitraires et les graphes connexes sans mineur K₅ privé d’une arête. Elle traite aussi les sous-graphes couvrants connexes et le modèle de Fortuin et Kasteleyn pour 0 < q < 1. |

Pour le théorème 2, on fixe les arêtes 01 et 23. On retire leurs quatre extrémités. Chaque composante restante doit remplir au moins une des conditions suivantes.

- Elle est voisine d’au plus trois des quatre extrémités.
- La matrice des poids des arêtes entre cette composante et les quatre extrémités est de rang un.
- Elle est formée de deux sommets joints, l’un relié à 0 et 1 et l’autre à 2 et 3, sans autre attache.

Ces conditions peuvent varier d’une composante à l’autre. En particulier, la conclusion vaut pour la paire choisie lorsque les quatre extrémités forment une couverture des arêtes du graphe.

## Étape manquante

Supprimons les arêtes 01 et 23 en gardant leurs extrémités. Soit D le poids des forêts qui séparent ces quatre sommets. En réintroduisant les deux arêtes avec poids x et y, écrivons

$$
Z(x,y)/D = n + Ax + By + uxy.
$$

L’inégalité exacte équivaut à **nu ≤ AB** pour des poids marqués strictement positifs. La note obtient **80nu < 81AB** pour les arêtes disjointes. Une violation exigerait au moins une composante voisine des quatre extrémités, de rang d’attache au moins deux, ne relevant pas non plus du troisième cas du théorème 2. La section 13 donne la formulation équivalente en termes de covariance de deux événements de connexion.

## Vérification

Les deux fichiers Lean utilisent seulement la bibliothèque standard de Lean 4.36.0. Le fichier `lean-toolchain` permet de sélectionner cette version avec elan.

```sh
lean --trust=0 ForestReduction.lean
lean --trust=0 Interface.lean
```

- [ForestReduction.lean](ForestReduction.lean) vérifie l’énumération des forêts, la réduction à quatre masses en poids entiers naturels, l’identité de covariance et la transmission de toute borne donnée sur ces masses. Le dernier espace de noms vérifie une somme de carrés sur les rationnels pour la table abstraite de la section 8.
- [Interface.lean](Interface.lean) vérifie les inégalités algébriques sur les rationnels pour les morceaux à trois contacts.
- Les preuves des deux théorèmes utilisent aussi des arguments sur papier et des résultats de stabilité et de remplacement cités dans la note. La formalisation Lean est partielle.

Les vérificateurs ont été testés avec Python 3.12 et SymPy 1.14. Les calculs reposent sur des entiers et des rationnels. Les 32 661 cas portent sur des domaines entiers de paramètres réels. La preuve n’utilise aucun échantillonnage de graphes.

```sh
python3 -m pip install -r requirements.txt
python3 ForestCertificate.py
python3 DoubleStar.py
python3 RCcheck.py
```

| Vérificateur | Portée | Journal |
| --- | --- | --- |
| [ForestCertificate.py](ForestCertificate.py) | Quinze partitions, corrections, certificat de signe, deux tables abstraites | [Sortie](checks/CertificateLog.txt) |
| [DoubleStar.py](DoubleStar.py) | Étoile, étoile double, recollement, différence globale, décomposition des variances | [Sortie](checks/DoubleStarLog.txt) |
| [RCcheck.py](RCcheck.py) | 72 paires sur le prisme triangulaire et K₃,₃, réparties en huit orbites | [Sortie](checks/RCcheckLog.txt) |
| Lean | Dépendances axiomatiques d’une sélection de théorèmes | [Sortie](checks/LeanLog.txt) |

Chaque PDF se compile en lançant deux fois `pdflatex` sur le fichier du même nom avec l’extension `.tex`.

## Travaux de référence

- I. O. Bado, [Negative edge correlation for uniform random forests on wheel graphs](https://doi.org/10.1016/j.spl.2026.110960).
- I. Kortchemski (dir.), [Connectivity inequalities and approximate negative correlation in random spanning forests](https://hexagonmath.org/2612.02026v1).
- S. Schubr, [Negative edge correlation across a three-terminal forest interface](https://doi.org/10.5281/zenodo.25313022) et [Stable stars, rank-one replacement and negative edge correlation in random forests](https://doi.org/10.5281/zenodo.25314130).
- G. Ding et C. Liu, [Excluding a small minor](https://www.math.lsu.edu/~ding/smallgraphs.pdf), théorème 3.3.

Ces notes de recherche, les explorations algébriques et les vérifications informatiques ont été préparées avec l’assistance d’OpenAI Codex. Aucune revendication de priorité n’est faite.
